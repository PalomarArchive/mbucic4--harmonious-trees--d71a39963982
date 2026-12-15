module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel

@[expose] public section

open scoped BigOperators
open Finset

namespace HarmoniousTrees.TradeWalk

variable {ι : Type*} {G : Type*}

/-- One left–right–left step with a positive and a negative edge. -/
structure Step (ι G : Type*) where
  row : G
  column : G
  nextRow : G
  positive : ι
  negative : ι

/-- The signs alternate, with adjacency certified at each intermediate row
and column. A closed path has equal initial and final rows. -/
inductive LegalPath [AddGroup G] (a : ι → G) : G → List (Step ι G) → G → Prop
  | nil (row : G) : LegalPath a row [] row
  | cons {row column nextRow finish : G} {positive negative : ι} {rest : List (Step ι G)}
      (hPositive : row + a positive = column)
      (hNegative : nextRow + a negative = column)
      (tail : LegalPath a nextRow rest finish) :
      LegalPath a row (⟨row, column, nextRow, positive, negative⟩ :: rest) finish

def steps [AddGroup G] (a : ι → G) (row : G) : List (ι × ι) → List (Step ι G)
  | [] => []
  | (positive, negative) :: rest =>
    let column := row + a positive
    let nextRow := column - a negative
    ⟨row, column, nextRow, positive, negative⟩ :: steps a nextRow rest

def shiftSum [AddGroup G] (a : ι → G) (pairs : List (ι × ι)) : G :=
  (pairs.map (fun (positive, negative) => a positive - a negative)).sum

theorem stepsLegal [AddCommGroup G] (a : ι → G) (row : G) (pairs : List (ι × ι)) :
    LegalPath a row (steps a row pairs) (row + shiftSum a pairs) := by
  induction pairs generalizing row with
  | nil => simpa [steps, shiftSum] using LegalPath.nil (a := a) row
  | cons pair rest ih =>
    obtain ⟨positive, negative⟩ := pair
    have hEnd : row + a positive - a negative + shiftSum a rest =
        row + shiftSum a ((positive, negative) :: rest) := by
      simp only [shiftSum, List.map_cons, List.sum_cons]
      abel
    simp only [steps]
    rw [← hEnd]
    exact LegalPath.cons rfl (sub_add_cancel _ _) (ih _)

@[simp] theorem stepsMapTypes [AddGroup G] (a : ι → G) (row : G)
    (pairs : List (ι × ι)) :
    (steps a row pairs).map (fun step => (step.positive, step.negative)) = pairs := by
  induction pairs generalizing row with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨positive, negative⟩ := pair
    simp [steps, ih]

/-- Counts one copy of a positive type and subtracts one copy of the negative type. -/
def change [DecidableEq ι] (pairs : List (ι × ι)) (i : ι) : ℤ :=
  ((pairs.map Prod.fst).count i : ℤ) - ((pairs.map Prod.snd).count i : ℤ)

private noncomputable def indicesWithCounts [Fintype ι] (multiplicity : ι → ℕ) : List ι :=
  (univ : Finset ι).toList.flatMap (fun i => List.replicate (multiplicity i) i)

private theorem countIndicesWithCounts [Fintype ι] [DecidableEq ι] (multiplicity : ι → ℕ)
    (i : ι) : (indicesWithCounts multiplicity).count i = multiplicity i := by
  simp [indicesWithCounts, List.count_flatMap, Function.comp_def, List.count_replicate,
    Finset.sum_map_toList]

private theorem lengthIndicesWithCounts [Fintype ι] (multiplicity : ι → ℕ) :
    (indicesWithCounts multiplicity).length = ∑ i, multiplicity i := by
  simp [indicesWithCounts, List.length_flatMap, Finset.sum_map_toList]

/-- Pair a balanced integer vector's positive and negative copies while
using precisely the absolute value of each coordinate as its total load. -/
theorem pairsOfZeroTotal [Fintype ι] [DecidableEq ι] (d : ι → ℤ) (h : ∑ i, d i = 0) :
    ∃ pairs : List (ι × ι), (∀ i, change pairs i = d i) ∧
      ∀ i, (pairs.map Prod.fst).count i + (pairs.map Prod.snd).count i = (d i).natAbs := by
  let pos := indicesWithCounts (fun i => (d i).toNat)
  let neg := indicesWithCounts (fun i => (-d i).toNat)
  have hCounts : (∑ i, ((d i).toNat : ℤ)) - (∑ i, ((-d i).toNat : ℤ)) = 0 := by
    rw [← sum_sub_distrib]
    simpa only [Int.toNat_sub_toNat_neg] using h
  have hLen : pos.length = neg.length := by
    simp only [pos, neg, lengthIndicesWithCounts]
    exact_mod_cast (sub_eq_zero.1 hCounts)
  refine ⟨pos.zip neg, ?_, ?_⟩
  · intro i
    simp only [change, List.map_fst_zip hLen.le, List.map_snd_zip hLen.ge, pos, neg,
      countIndicesWithCounts, Int.toNat_sub_toNat_neg]
  · intro i
    simp only [List.map_fst_zip hLen.le, List.map_snd_zip hLen.ge, pos, neg,
      countIndicesWithCounts, Int.toNat_add_toNat_neg_eq_natAbs]

theorem shiftSum_eq_displacement [Fintype ι] [DecidableEq ι] {n : ℕ} (a : ι → ZMod n)
    (pairs : List (ι × ι)) :
    shiftSum a pairs = ∑ i, (change pairs i : ZMod n) * a i := by
  induction pairs with
  | nil => simp [shiftSum, change]
  | cons pair rest ih =>
    obtain ⟨positive, negative⟩ := pair
    have hchange (i : ι) : change ((positive, negative) :: rest) i =
        (if positive = i then 1 else 0) - (if negative = i then 1 else 0) + change rest i := by
      simp only [change, List.map_cons, List.count_cons, beq_iff_eq, Int.natCast_add]
      split <;> split <;> simp <;> omega
    simp only [shiftSum, List.map_cons, List.sum_cons, hchange, Int.cast_add, Int.cast_sub,
      Int.cast_ite, Int.cast_one, Int.cast_zero, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib,
      ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    rw [← ih]
    rfl

/-- A paired signed expression with zero displacement yields the closed
alternating walk used before the splitting step in the manuscript. -/
theorem closedWalkOfZeroDisplacement [Fintype ι] [DecidableEq ι] {n : ℕ}
    (a : ι → ZMod n) (start : ZMod n) (pairs : List (ι × ι))
    (h : ∑ i, (change pairs i : ZMod n) * a i = 0) :
    ∃ walk : List (Step ι (ZMod n)),
      LegalPath a start walk start ∧
        walk.map (fun step => (step.positive, step.negative)) = pairs := by
  have hShift := shiftSum_eq_displacement a pairs
  rw [h] at hShift
  refine ⟨steps a start pairs, ?_, stepsMapTypes a start pairs⟩
  simpa only [hShift, add_zero] using stepsLegal a start pairs

end HarmoniousTrees.TradeWalk
