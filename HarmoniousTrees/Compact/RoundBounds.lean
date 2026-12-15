module

public import HarmoniousTrees.Compact.ClosingSites
public import HarmoniousTrees.Compact.ClosingBounds

@[expose] public section

/-! Bounds for all reserved sites and the hub leaves used by one
closing round. -/

namespace HarmoniousTrees.Compact.IntegralClosing

open RootedChains TwoRootedChains ClosingLayout

variable {g : Fin 3 → ClosingGroup} {ordinary : List ℤ} {negative : Fin 3 → List ℤ}
  {S : Finset ℤ} {aHub bHub : ℤ} (Q : IntegralClosing g ordinary negative S aHub bHub)

private theorem abs_raw_eval_bound {r : RawRow} {D : ℕ} {w x W X H : ℤ}
    (hR : rowBound D H r) (hw : |w| ≤ W) (hx : |x| ≤ X) :
    |evalRaw w x r| ≤ (D:ℤ)*W+(D:ℤ)*X+H := by
  have hw₀ : 0 ≤ W := (abs_nonneg _).trans hw
  have hx₀ : 0 ≤ X := (abs_nonneg _).trans hx
  have ha : |(r.coeff.1 : ℤ)*w| ≤ (D:ℤ)*W := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (r.coeff.1:ℤ))]
    exact mul_le_mul (by exact_mod_cast hR.1) hw (abs_nonneg _) (by positivity)
  have hb : |(r.coeff.2 : ℤ)*x| ≤ (D:ℤ)*X := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (r.coeff.2:ℤ))]
    exact mul_le_mul (by exact_mod_cast hR.2.1) hx (abs_nonneg _) (by positivity)
  have hh := abs_add_le ((r.coeff.1 : ℤ)*w+(r.coeff.2 : ℤ)*x) r.offset
  have he := abs_add_le ((r.coeff.1 : ℤ)*w) ((r.coeff.2 : ℤ)*x)
  unfold evalRaw
  linarith [hR.2.2]

theorem finite_interval_use :
    (Q.interval.arrows.length : ℤ) ≤ ClosingLayout.B g 0+aHub*bHub :=
  Q.interval.length_le.trans (Q.interval.width_upper.trans
    (add_le_add Q.deficit_lt.le le_rfl))

theorem signed_site_count :
    Fintype.card (SignedSite g (closingOffsets ordinary Q.capacity) negative) =
      (∑ i : Fin 3, ((g i).rows.length+(negative i).length)) + ordinary.length + Q.capacity := by
  simp only [Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
  have hExtra : (∑ i : Fin 3, ((closingOffsets ordinary Q.capacity) i).length) =
      ordinary.length + Q.capacity := by
    simp [Fin.sum_univ_three,closingOffsets,reservedOffsets,chain_labels_length]
  rw [hExtra,Finset.sum_add_distrib]
  omega

theorem reserved_card_bound :
    Q.reserved.card ≤ (∑ i : Fin 3, ((g i).rows.length+(negative i).length)) +
      ordinary.length + Q.capacity := by
  rw [← Q.signed_site_count]
  change (Finset.univ.image Q.evalSite).card ≤ _
  exact Finset.card_image_le.trans (by rw [Finset.card_univ])

theorem reserved_abs_bound {D : ℕ} {C W X H N Y : ℤ}
    (hCoord : ∀ i, |Q.coordinates i| ≤ C)
    (hInput : ∀ i, |Q.input i| ≤ W)
    (hParam : ∀ i, |Q.parameters i| ≤ X)
    (hRaw : ∀ i r, r ∈ (g i).rows → rowBound D H r)
    (hNeg : ∀ i d, d ∈ negative i → |d| ≤ N)
    (hOrd : ∀ y ∈ labels Int.add 0 ordinary, |y| ≤ Y) :
    ∀ z ∈ Q.reserved, |z| ≤
      max ((D:ℤ)*W+(D:ℤ)*X+H) (max (C+max Y (Q.capacity:ℤ)) (N+X)) := by
  intro z hz
  obtain ⟨site,_,rfl⟩ := Finset.mem_image.mp hz
  rcases site with (⟨i,k⟩|⟨i,k⟩)|⟨i,k⟩
  · have h := abs_raw_eval_bound (hRaw i _ (List.get_mem _ k)) (hInput i) (hParam i)
    exact h.trans (le_max_left _ _)
  · let offs := (closingOffsets ordinary Q.capacity) i
    have hI : |offs.get k| ≤ max Y (Q.capacity:ℤ) := by
      fin_cases i
      · exact (hOrd _ (List.get_mem _ k)).trans (le_max_left _ _)
      · have hm := mem_reservedOffsets.mp (List.get_mem (reservedOffsets Q.capacity) k)
        have hv : |offs.get k| ≤ (Q.capacity:ℤ) := by
          change |(reservedOffsets Q.capacity).get k| ≤ _
          rw [abs_of_neg hm.2]
          omega
        exact hv.trans (le_max_right _ _)
      · exact k.elim0
    have h := abs_add_le (Q.coordinates i) (offs.get k)
    exact (h.trans (add_le_add (hCoord i) hI)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · have ha := hNeg i _ (List.get_mem _ k)
    have hh := abs_add_le ((negative i).get k) (-Q.parameters i)
    rw [abs_neg] at hh
    change |(negative i).get k-Q.parameters i| ≤ _
    rw [sub_eq_add_neg]
    exact (hh.trans (add_le_add ha (hParam i))).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end HarmoniousTrees.Compact.IntegralClosing
