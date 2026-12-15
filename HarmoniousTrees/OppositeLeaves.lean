module

public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic

@[expose] public section

/-! Match as many leaves as possible across two parents with opposite labels. -/

namespace HarmoniousTrees

theorem ofFn_get_as {A : Type*} {n : ℕ} (xs : List A) (h : xs.length = n) :
    (List.ofFn fun i : Fin n => xs.get (Fin.cast h.symm i)) = xs := by
  subst n
  exact List.ofFn_get xs

theorem interleaved_pairs_perm {A : Type*} {n : ℕ} (left right : Fin n → A) :
    ((List.ofFn fun i => [left i, right i]).flatten).Perm (List.ofFn left ++ List.ofFn right) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.flatten_cons, List.cons_append, List.nil_append]
    apply List.Perm.cons
    refine ((ih (fun i => left i.succ) (fun i => right i.succ)).cons (right 0)).trans ?_
    exact List.perm_middle.symm

structure OppositeLeafOrder {A : Type*} (left right : List A) where
  m : ℕ
  k : ℕ
  leftExtra : Bool
  pairLeft : Fin m → A
  pairRight : Fin m → A
  extra : Fin k → A
  pairLeft_mem : ∀ i, pairLeft i ∈ left
  pairRight_mem : ∀ i, pairRight i ∈ right
  extra_mem : ∀ i, extra i ∈ if leftExtra then left else right
  perm : (List.ofFn extra ++ (List.ofFn fun i => [pairLeft i, pairRight i]).flatten).Perm (left ++ right)

/-- The paired rows and the one-sided remainder exhaust the original leaf lists. -/
def oppositeLeafOrder {A : Type*} (left right : List A) : OppositeLeafOrder left right := by
  let m := min left.length right.length
  let atLeft : Bool := decide (right.length ≤ left.length)
  let rem := if atLeft then left.drop m else right.drop m
  have hLeftLength : (left.take m).length = m := by simp [m]
  have hRightLength : (right.take m).length = m := by simp [m]
  let pL (i : Fin m) := (left.take m).get (Fin.cast hLeftLength.symm i)
  let pR (i : Fin m) := (right.take m).get (Fin.cast hRightLength.symm i)
  refine ⟨m, rem.length, atLeft, pL, pR, rem.get, ?_, ?_, ?_, ?_⟩
  · intro i
    exact List.mem_of_mem_take (List.get_mem _ _)
  · intro i
    exact List.mem_of_mem_take (List.get_mem _ _)
  · intro i
    have hr : (if atLeft then left else right).drop m = rem := by
      unfold rem
      split <;> rfl
    have hI : rem.get i ∈ (if atLeft then left else right).drop m := by
      rw [hr]
      exact List.get_mem rem i
    exact List.mem_of_mem_drop hI
  · have hpL : List.ofFn pL = left.take m := ofFn_get_as _ hLeftLength
    have hpR : List.ofFn pR = right.take m := ofFn_get_as _ hRightLength
    refine (List.Perm.append_left _ (interleaved_pairs_perm pL pR)).trans ?_
    rw [List.ofFn_get, hpL, hpR]
    by_cases h : right.length ≤ left.length
    · have hm : m = right.length := Nat.min_eq_right h
      have hRem : rem = left.drop m := by simp [rem, atLeft, h]
      rw [hRem, show right.take m = right by rw [hm, List.take_length]]
      exact (List.perm_append_comm_assoc _ _ _).trans (by simp [← List.append_assoc, List.take_append_drop])
    · have hm : m = left.length := Nat.min_eq_left (Nat.le_of_not_ge h)
      have hRem : rem = right.drop m := by simp [rem, atLeft, h]
      rw [hRem, show left.take m = left by rw [hm, List.take_length]]
      refine (List.perm_append_comm_assoc _ _ _).trans ((List.Perm.append_left left List.perm_append_comm).trans ?_)
      simp [List.take_append_drop]

end HarmoniousTrees
