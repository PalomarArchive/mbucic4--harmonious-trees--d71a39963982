module

public import HarmoniousTrees.Compact.ReturnLayout

@[expose] public section

/-! Count the site forms in which a particular batch variable occurs. -/

namespace HarmoniousTrees.Compact

variable {Batch Req Old : Type*} [DecidableEq Batch] [Fintype Batch] [Fintype Req] [Fintype Old]

theorem layoutSupport_card_le {digit : Batch → ℤ} (old : Old → EarlierSite Batch)
    (paths : Req → TwoDigitPath digit) (b : Batch) :
    let oldSupport := Finset.univ.filter (fun o => b ∈ ((old o).form digit).support)
    let starts := Finset.univ.filter (fun r => b ∈ (paths r).start.support)
    let first := Finset.univ.filter (fun r => (paths r).first = b)
    let second := Finset.univ.filter (fun r => (paths r).second = b)
    ((Finset.univ : Finset (Old ⊕ (Req × Interior))).filter
        (fun s => b ∈ (layoutForm old paths s).support)).card ≤
      oldSupport.card + 3 * (starts.card + first.card + second.card) := by
  classical
  let oldSupport := Finset.univ.filter (fun o => b ∈ ((old o).form digit).support)
  let starts := Finset.univ.filter (fun r => b ∈ (paths r).start.support)
  let first := Finset.univ.filter (fun r => (paths r).first = b)
  let second := Finset.univ.filter (fun r => (paths r).second = b)
  let requests := starts ∪ first ∪ second
  let support := (Finset.univ : Finset (Old ⊕ (Req × Interior))).filter
    (fun s => b ∈ (layoutForm old paths s).support)
  have hSub : support ⊆ oldSupport.disjSum (requests ×ˢ Finset.univ) := by
    intro index hi
    have hs := (Finset.mem_filter.mp hi).2
    rcases index with o | ⟨r, position⟩
    · exact Finset.mem_disjSum.mpr (Or.inl ⟨o, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩)
    · have hr : r ∈ requests := by
        by_contra hn
        have hStart : (paths r).start.coeff b = 0 := by
          by_contra hNonzero
          exact hn (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (AffineForm.mem_support _ _).mpr hNonzero⟩)))
        have hFirst : b ≠ (paths r).first := by
          intro he
          exact hn (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, he.symm⟩)))
        have hSecond : b ≠ (paths r).second := by
          intro he
          exact hn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm⟩))
        have hNonzero : ((paths r).site position).coeff b ≠ 0 := (AffineForm.mem_support _ _).mp hs
        exact hNonzero (by simp [TwoDigitPath.site, hStart, hFirst, hSecond])
      exact Finset.mem_disjSum.mpr (Or.inr ⟨(r, position), Finset.mem_product.mpr ⟨hr, Finset.mem_univ _⟩, rfl⟩)
  have hInterior : Fintype.card Interior = 3 := by decide
  have hRequests : requests.card ≤ starts.card + first.card + second.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  calc
    support.card ≤ (oldSupport.disjSum (requests ×ˢ (Finset.univ : Finset Interior))).card :=
      Finset.card_le_card hSub
    _ = oldSupport.card + 3 * requests.card := by
      simp [Finset.card_disjSum, Finset.card_product, hInterior, Nat.mul_comm]
    _ ≤ oldSupport.card + 3 * (starts.card + first.card + second.card) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hRequests) _

theorem choose_layout_with_count_bounds {digit : Batch → ℤ} {I A C K : ℕ}
    (hI : 0 < I) (hK : 0 < K) (hSize : Fintype.card (Old ⊕ (Req × Interior)) ≤ C * I)
    (hKLarge : 2 * A * C ≤ K)
    (old : Old → EarlierSite Batch) (paths : Req → TwoDigitPath digit)
    (hInj : Function.Injective (layoutForm old paths))
    (hCount : ∀ b : Batch, ((Finset.univ : Finset (Old ⊕ (Req × Interior))).filter
      (fun s => b ∈ (layoutForm old paths s).support)).card ≤ A) :
    ∃ values : Batch → ℤ, (∀ b, values b ∈ Set.Icc (8 * (K * I : ℕ) : ℤ) (9 * (K * I : ℕ) : ℤ)) ∧
      Function.Injective (fun s => (layoutForm old paths s).eval values) := by
  have hQ : (0 : ℤ) < (K * I : ℕ) := by exact_mod_cast Nat.mul_pos hK hI
  refine choose_layout_values hQ old paths hInj (fun b => ?_)
  rw [Int.toNat_natCast]
  have hBudget := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hCount b)) hSize
  have hLarge := Nat.mul_le_mul_right I hKLarge
  rw [← Nat.mul_assoc] at hBudget
  exact Nat.lt_succ_of_le (hBudget.trans hLarge)

theorem reservoir_layout_total_bound {I k B core exceptional doubled walk requests : ℕ}
    (hI₁ : k ≤ I) (hI₂ : 3 * B + 70 ≤ I) (hCore : core ≤ 2 * (I + k))
    (hExceptional : exceptional ≤ 3 * B) (hDoubled : doubled ≤ 2 * (I + k))
    (hWalk : walk ≤ 70 + 3 * (I + k)) (hRequests : requests ≤ I + k) :
    core + exceptional + doubled + walk + 3 * (2 * requests) ≤ 27 * I := by omega

theorem reservoir_layout_support_bound {B oldCore doubled first second starts : ℕ}
    (hCore : oldCore ≤ 4 * (B + 1)) (hDoubled : doubled ≤ 8)
    (hStarts : starts ≤ 4) (hFirst : first ≤ 2 * B) (hSecond : second ≤ 2 * B) :
    oldCore + doubled + 3 * (starts + first + second) ≤ 16 * B + 24 := by omega

end HarmoniousTrees.Compact
