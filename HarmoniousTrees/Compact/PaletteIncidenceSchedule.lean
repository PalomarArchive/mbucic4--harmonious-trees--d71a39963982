module

public import HarmoniousTrees.Compact.AdaptiveTail

@[expose] public section

/-! Charge an incidence at the first stage where both of its observations are present. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact

variable {I E A : Type*} [DecidableEq I] [DecidableEq E] [Fintype A]

noncomputable def paletteIncidenceScore (types : Finset I) (observations : Finset E)
    (weight : I → ℝ) (test : I → E → Prop) : ℝ := by
  classical
  exact ∑ i ∈ types, ∑ e ∈ observations, if test i e then weight i else 0

theorem paletteIncidenceScore_union (known newTypes : Finset I) (old new : Finset E)
    (hTypes : Disjoint known newTypes) (hObservations : Disjoint old new)
    (weight : I → ℝ) (test : I → E → Prop) :
    paletteIncidenceScore (known ∪ newTypes) (old ∪ new) weight test =
      paletteIncidenceScore known old weight test +
        (paletteIncidenceScore known new weight test +
        paletteIncidenceScore newTypes old weight test + paletteIncidenceScore newTypes new weight test) := by
  classical
  simp_rw [paletteIncidenceScore, sum_union hTypes, sum_union hObservations, sum_add_distrib]
  ring

theorem paletteIncidenceScore_congr {types : Finset I} {observations : Finset E} (weight : I → ℝ)
    {p q : I → E → Prop} (h : ∀ i ∈ types, ∀ e ∈ observations, p i e ↔ q i e) :
    paletteIncidenceScore types observations weight p = paletteIncidenceScore types observations weight q := by
  classical
  unfold paletteIncidenceScore
  refine sum_congr rfl (fun i hi => sum_congr rfl (fun e he => ?_))
  simp only [h i hi e he]

theorem paletteIncidenceScore_mono {types moreTypes : Finset I} {observations moreObservations : Finset E}
    (hTypes : types ⊆ moreTypes) (hObservations : observations ⊆ moreObservations)
    (weight : I → ℝ) (hWeight : ∀ i, 0 ≤ weight i) {p q : I → E → Prop}
    (h : ∀ i ∈ types, ∀ e ∈ observations, p i e → q i e) :
    paletteIncidenceScore types observations weight p ≤ paletteIncidenceScore moreTypes moreObservations weight q := by
  classical
  unfold paletteIncidenceScore
  have h₀ (i : I) (e : E) : 0 ≤ if q i e then weight i else 0 := by
    split_ifs <;> first | exact hWeight i | rfl
  refine (sum_le_sum (fun i hi => ?_)).trans (sum_le_sum_of_subset_of_nonneg hTypes
    (fun i _ _ => sum_nonneg (fun e _ => h₀ i e)))
  refine (sum_le_sum (fun e he => ?_)).trans (sum_le_sum_of_subset_of_nonneg hObservations (fun e _ _ => h₀ i e))
  by_cases hp : p i e
  · rw [ite_eq_left hp, ite_eq_left (h i hi e he hp)]
  · rw [ite_eq_right hp]
    exact h₀ i e

theorem paletteIncidenceScore_eq_history (known : ℕ → Finset I) (seen : ℕ → Finset E)
    (newTypes : ℕ → Finset I) (newObservations : ℕ → Finset E)
    (hInitial : known 0 = ∅ ∨ seen 0 = ∅)
    (hTypes : ∀ j, known (j + 1) = known j ∪ newTypes j)
    (hObservations : ∀ j, seen (j + 1) = seen j ∪ newObservations j)
    (hTypesDisj : ∀ j, Disjoint (known j) (newTypes j))
    (hObsDisj : ∀ j, Disjoint (seen j) (newObservations j))
    (weight : I → ℝ) (test : ∀ j, (Fin j → A) → I → E → Prop)
    (hStable : ∀ j (hist : Fin (j + 1) → A), ∀ i ∈ known j, ∀ e ∈ seen j,
      test (j + 1) hist i e ↔ test j (Fin.init hist) i e)
    (extendTest : ∀ j, (Fin j → A) → A → I → E → Prop)
    (hExtend : ∀ j hist, extendTest j (Fin.init hist) (hist (Fin.last j)) = test (j + 1) hist)
    (k : ℕ) (history : Fin k → A) :
    paletteIncidenceScore (known k) (seen k) weight (test k history) =
      historyScore (fun j hist a =>
        paletteIncidenceScore (known j) (newObservations j) weight (extendTest j hist a) +
        paletteIncidenceScore (newTypes j) (seen j) weight (extendTest j hist a) +
        paletteIncidenceScore (newTypes j) (newObservations j) weight (extendTest j hist a)) k history := by
  induction k with
  | zero =>
    rcases hInitial with h | h <;> simp [h, paletteIncidenceScore, historyScore]
  | succ k ih =>
    rw [hTypes k, hObservations k, paletteIncidenceScore_union _ _ _ _ (hTypesDisj k) (hObsDisj k)]
    rw [paletteIncidenceScore_congr weight (hStable k history), ih,
      historyScore, hExtend k history]

end HarmoniousTrees.Compact
