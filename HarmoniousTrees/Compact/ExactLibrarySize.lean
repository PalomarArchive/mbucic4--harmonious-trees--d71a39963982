module

public import HarmoniousTrees.Compact.ExactIncidence

@[expose] public section

/-! Polynomial bounds on the number of auxiliary occurrences and same-symbol partners. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

open CubeTransfers DenseExact HallPaige DigitTrades

noncomputable section

variable {d b n : ℕ}

private theorem signedTerms_length_bound {U : Type*} (terms : List (U × ℤ))
    (hCoef : ∀ q ∈ terms, q.2.natAbs ≤ 2) : (signedTerms terms).length ≤ 2*terms.length := by
  induction terms with
  | nil => simp [signedTerms]
  | cons u tail ih =>
    have hHead := hCoef u (List.mem_cons_self)
    have hTail := ih (fun q hq => hCoef q (List.mem_cons_of_mem _ hq))
    simp only [signedTerms,List.flatMap_cons,List.length_append,List.length_replicate,List.length_cons]
    change _ + (signedTerms tail).length ≤ _
    omega

theorem exactTokenTerms_length_le (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ)
    (hW : ∀ x k, |w x k| ≤ 1) (t : ExactRowToken d b) :
    (exactTokenTerms a w t).length ≤ 2*(b+3) := by
  have hD (x j : ℕ) : (digit 2 x j : ℤ).natAbs ≤ 2 := by
    rw [Int.natAbs_natCast]
    exact (Nat.mod_lt (x / 2^j) (show 0 < 2 by decide)).le
  obtain ⟨row,q,s⟩ := t
  rw [exactTokenTerms,List.length_map]
  change (signedTerms (exactRowTerms a w row)).length ≤ _
  refine (signedTerms_length_bound _ ?_).trans (Nat.mul_le_mul_left 2 ?_)
  · intro q hq
    rcases row with x | x | ⟨j,x⟩ | ⟨k,e⟩ | ⟨j,e⟩
    · simp only [exactRowTerms,List.singleton_append,List.mem_cons,List.mem_append,List.mem_ofFn] at hq
      rcases hq with (rfl | ⟨j,hj⟩) | ⟨k,hk⟩
      · norm_num
      · rw [← hj]
        simpa only [Int.natAbs_neg] using hD (a x).val j
      · rw [← hk]
        simp only [Int.natAbs_neg]
        have h := abs_le.mp (hW x k)
        omega
    · obtain ⟨j,hj⟩ := List.mem_ofFn.mp hq
      rw [← hj]
      exact hD n j
    · simp only [exactRowTerms,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl <;> norm_num
    · simp only [exactRowTerms,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl <;> norm_num
    · simp only [exactRowTerms,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl <;> norm_num
  · rcases row with x | x | ⟨j,x⟩ | ⟨k,e⟩ | ⟨j,e⟩ <;> simp [exactRowTerms] <;> omega

private theorem allTokenOccurrences_card_le (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ)
    (hW : ∀ x k, |w x k| ≤ 1) (tokens : Finset (ExactRowToken d b)) :
    (tokens.sigma (fun t => (univ : Finset (Fin (exactTokenTerms a w t).length)))).card ≤
      2*(b+3)*tokens.card := by
  rw [card_sigma]
  calc
    _ ≤ ∑ _ ∈ tokens, 2*(b+3) := by
      apply sum_le_sum
      intro t _
      rw [card_univ,Fintype.card_fin]
      exact exactTokenTerms_length_le a w hW t
    _ = _ := by simp [Nat.mul_comm]

variable [NeZero n] {R : Triple (ZMod n)}

theorem ReserveRelationLibrary.occurrences_card_le (L : ReserveRelationLibrary R) (b : ℕ) :
    (L.occurrences b).card ≤ 2*(b+3)*(16*(2^L.d*(2+b+L.d*(2+b)))) := by
  apply (card_le_card (filter_subset _ _)).trans
  apply (allTokenOccurrences_card_le L.label L.coordinate L.coordinate_bound _).trans
  apply Nat.mul_le_mul_left
  have ht : L.tokens b ⊆ (univ : Finset (ExactRelationRow L.d b (Fin 2))).sigma (fun _ => univ) :=
    fun t _ => mem_sigma.mpr ⟨mem_univ _,mem_univ _⟩
  refine (card_le_card ht).trans ((row_tokens_card_bound _).trans_eq ?_)
  rw [card_univ,card_exactRelationRow,Fintype.card_fin]

theorem ReserveRelationLibrary.symbol_fibre_card_le (L : ReserveRelationLibrary R) (b : ℕ)
    (a : ExactSymbol L.d) :
    ((L.occurrences b).filter (fun o => (occurrenceTerm L.label L.coordinate o).1=a)).card ≤
      2*(b+3)*(16*((2+b)*(1+2*L.d))) := by
  let T := (rowsTouching (b := b) a.cubePoint).sigma
    (fun row => (univ : Finset (Fin (exactRowCapacity row) × Bool)))
  have hSub : (L.occurrences b).filter (fun o => (occurrenceTerm L.label L.coordinate o).1=a) ⊆
      T.sigma (fun t => (univ : Finset (Fin (exactTokenTerms L.label L.coordinate t).length))) := by
    intro o ho
    have hAt := occurrence_at_cube_site L.label L.coordinate o
    rw [(mem_filter.mp ho).2] at hAt
    exact mem_sigma.mpr ⟨mem_sigma.mpr ⟨mem_rowsTouching_of_cube_site a.cubePoint hAt,mem_univ _⟩,mem_univ _⟩
  refine (card_le_card hSub).trans ((allTokenOccurrences_card_le _ _ L.coordinate_bound T).trans ?_)
  exact Nat.mul_le_mul_left _ ((row_tokens_card_bound _).trans
    (Nat.mul_le_mul_left _ (rowsTouching_card a.cubePoint)))

end

end HarmoniousTrees.CompactDense
