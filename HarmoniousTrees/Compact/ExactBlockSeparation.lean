module

public import HarmoniousTrees.Compact.ExactBlockForms

@[expose] public section

/-! Equal-slope block requests have distinct sites at every prohibited shift. -/

open Finset

namespace HarmoniousTrees.CompactDense

variable {I : Type*} [DecidableEq I] [Fintype I] {n : ℕ} [NeZero n]

def blockSitePart (j : Fin 6) : Fin 3 := ![0,1,0,1,2,2] j

def blockLabelWindow (n : ℕ) : Finset (ZMod n) := {0,2,-2,4,-4,6,-6}

def blockConflictShifts (i j : Fin 6) : Finset (ZMod n) :=
  if (blockSitePart i = 0 ∧ blockSitePart j ≠ 2) ∨
      (blockSitePart j = 0 ∧ blockSitePart i ≠ 2) then blockLabelWindow n
  else if blockSitePart i = 2 ∧ blockSitePart j = 2 then {0,2,-2} else {0}

private theorem blockLabelWindow_neg (r : ZMod n) : -r ∈ blockLabelWindow n ↔ r ∈ blockLabelWindow n := by
  simp only [blockLabelWindow,mem_insert,mem_singleton,neg_eq_iff_eq_neg,neg_neg,neg_zero]
  tauto

theorem block_equal_slopes_separate (P : BlockPlan I (ZMod n)) (hp : ∀ j, P.previous j ≠ j)
    (ha : ∀ j, P.input 0 j ≠ 0) (hb : ∀ j, P.input 1 j ≠ 0)
    (hPhase : ∀ j, P.phase j ∉ blockLabelWindow n)
    (hPhaseInput : ∀ j, P.phase j ≠ P.input 1 j)
    {f g : Fin 6 × I} (hDistinct : f ≠ g)
    (hCoeff : slotCoeff P.previous f = slotCoeff P.previous g)
    {δ : ZMod n} (hShift : δ ∈ blockConflictShifts f.1 g.1) :
    slotConstant P f - slotConstant P g ≠ δ := by
  obtain ⟨hPos,hNeg⟩ := (slotCoeff_eq_iff P.previous hp f g).mp hCoeff
  rcases f with ⟨u,i⟩
  rcases g with ⟨v,j⟩
  fin_cases u <;> fin_cases v
  all_goals simp [positiveSlot,negativeSlot] at hPos hNeg
  all_goals try exact (hDistinct (by subst_vars; rfl)).elim
  all_goals
    simp only [blockConflictShifts,blockSitePart,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_succ,Prod.fst] at hShift
  all_goals try simp [blockConflictShifts,blockSitePart] at hShift
  all_goals subst_vars
  all_goals intro he
  case «0».«2» =>
    change -P.input 1 j-(-P.input 1 j+P.phase j) = δ at he
    have h : -P.phase j = δ := by linear_combination he
    exact hPhase j ((blockLabelWindow_neg _).mp (by rwa [h]))
  case «0».«4» =>
    change -P.input 1 i-0 = 0 at he
    apply hb i
    linear_combination -he
  case «1».«5» =>
    change P.input 1 (P.previous j)-(P.input 0 j+P.input 1 (P.previous j)) = 0 at he
    apply ha j
    linear_combination -he
  case «2».«0» =>
    change (-P.input 1 j+P.phase j)-(-P.input 1 j) = δ at he
    have h : P.phase j = δ := by linear_combination he
    exact hPhase j (by rwa [h])
  case «2».«4» =>
    change (-P.input 1 i+P.phase i)-0 = 0 at he
    apply hPhaseInput i
    linear_combination he
  case «4».«0» =>
    change 0-(-P.input 1 j) = 0 at he
    apply hb j
    linear_combination he
  case «4».«2» =>
    change 0-(-P.input 1 j+P.phase j) = 0 at he
    apply hPhaseInput j
    linear_combination -he
  case «5».«1» =>
    change (P.input 0 i+P.input 1 (P.previous i))-P.input 1 (P.previous i) = 0 at he
    apply ha i
    linear_combination he

end HarmoniousTrees.CompactDense
