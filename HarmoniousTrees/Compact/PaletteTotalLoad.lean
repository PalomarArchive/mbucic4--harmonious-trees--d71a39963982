module

public import HarmoniousTrees.Compact.PaletteRawLoad
public import HarmoniousTrees.Compact.PaletteTradeLoad

@[expose] public section

/-! Sum matching-cell loads over all cells of one type. -/

namespace HarmoniousTrees.Compact

open Finset CycleTrades TradeWalk

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype G]

theorem sum_pathLoad_by_type (word : List (Edge I G)) (i : I) :
    (∑ x : G, pathLoad word i x) = ((word.map traversalType).count i : ℝ) := by
  classical
  induction word with
  | nil => simp [pathLoad]
  | cons e rest ih =>
    have hOne : (∑ x : G, |edgeContribution i x e|) = if traversalType e = i then 1 else 0 := by
      cases e with
      | positive j y z | negative j y z =>
        by_cases h : j = i <;> simp [edgeContribution, traversalType, h, apply_ite (abs : ℝ → ℝ)]
    simp only [List.map_cons, List.count_cons, beq_iff_eq, pathLoad, List.sum_cons, sum_add_distrib] at ih ⊢
    rw [hOne, ih]
    by_cases he : traversalType e = i <;> simp [he, add_comm]

variable [AddCommGroup G]

private theorem typeCount_append (left right : List (Edge I G)) (i : I) :
    ((left ++ right).map traversalType).count i =
      (left.map traversalType).count i + (right.map traversalType).count i := by
  rw [List.map_append, List.count_append]

theorem realisedWord_type_count (shift : I → G) (word : List (I × I)) (start : Sum G G) (i : I) :
    ((realisedWord shift word start).map traversalType).count i = wordOccurrences word i := by
  induction word generalizing start with
  | nil => cases start <;> rfl
  | cons p rest ih =>
    have hPair : (realisedWord shift [p] start).map traversalType = [p.1, p.2] := by
      cases start <;> rfl
    have hWord : p :: rest = [p] ++ rest := rfl
    rw [hWord, realisedWord_append, typeCount_append, hPair, ih, wordOccurrences_append]
    simp [wordOccurrences, List.count_cons, add_comm]

theorem total_realisedWord_load (shift : I → G) (word : List (I × I)) (start : Sum G G) (i : I) :
    (∑ x : G, pathLoad (realisedWord shift word start) i x) = (wordOccurrences word i : ℝ) := by
  rw [sum_pathLoad_by_type, realisedWord_type_count]

end HarmoniousTrees.Compact
