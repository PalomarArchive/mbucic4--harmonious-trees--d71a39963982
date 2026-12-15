module

public import HarmoniousTrees.Compact.CyclicFibres

@[expose] public section

/-! The invalid choices for a signed affine catalogue occupy bounded fibres. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

variable {n : ℕ} [NeZero n] {J : Type*} [DecidableEq J]

def affineComparisonChoices (tests : Finset (J × J × ZMod n)) (slope : J → ℤ)
    (offset : J → ZMod n) : Finset (ZMod n) :=
  univ.filter (fun x => ∀ e ∈ tests,
    (slope e.1 : ZMod n)*x+offset e.1-((slope e.2.1 : ZMod n)*x+offset e.2.1) ≠ e.2.2)

theorem invalid_affine_choices_le (tests : Finset (J × J × ZMod n)) (slope : J → ℤ)
    (offset : J → ZMod n) (C : ℕ)
    (hSlope : ∀ e ∈ tests, (slope e.1-slope e.2.1).natAbs ≤ C)
    (hNonconstant : ∀ e ∈ tests, slope e.1 = slope e.2.1 → offset e.1-offset e.2.1 ≠ e.2.2) :
    (univ \ affineComparisonChoices tests slope offset).card ≤ tests.card*C := by
  classical
  let fibre (e : J × J × ZMod n) := (univ : Finset (ZMod n)).filter (fun x =>
    ((slope e.1-slope e.2.1 : ℤ) : ZMod n)*x+(offset e.1-offset e.2.1)=e.2.2)
  have hSub : univ \ affineComparisonChoices tests slope offset ⊆ tests.biUnion fibre := by
    intro x hx
    have hp := (mem_sdiff.mp hx).2
    simp only [affineComparisonChoices,mem_filter,mem_univ,true_and] at hp
    push_neg at hp
    obtain ⟨e,he,hEq⟩ := hp
    apply mem_biUnion.mpr
    refine ⟨e,he,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    push_cast
    linear_combination hEq
  have hF (e : J × J × ZMod n) (he : e ∈ tests) : (fibre e).card ≤ C := by
    by_cases h : slope e.1=slope e.2.1
    · have hEmpty : fibre e = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hNonconstant e he h (by simpa [h] using (mem_filter.mp hx).2)
      simp [hEmpty]
    · exact (int_affine_fibre_card_le (sub_ne_zero.mpr h) (offset e.1-offset e.2.1) e.2.2).trans (hSlope e he)
  exact (card_le_card hSub).trans (card_biUnion_le.trans (by simpa using sum_le_sum hF))

theorem affine_comparison_choices_card (tests : Finset (J × J × ZMod n)) (slope : J → ℤ)
    (offset : J → ZMod n) (C : ℕ)
    (hSlope : ∀ e ∈ tests, (slope e.1-slope e.2.1).natAbs ≤ C)
    (hNonconstant : ∀ e ∈ tests, slope e.1 = slope e.2.1 → offset e.1-offset e.2.1 ≠ e.2.2) :
    n-tests.card*C ≤ (affineComparisonChoices tests slope offset).card := by
  have hBad := invalid_affine_choices_le tests slope offset C hSlope hNonconstant
  rw [card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card] at hBad
  omega

end HarmoniousTrees.CompactDense
