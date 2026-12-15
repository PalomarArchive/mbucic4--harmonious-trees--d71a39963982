module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Zip
public import Mathlib.Tactic

@[expose] public section

/-! Match children across opposite parents, using leaves for all provider
core children and keeping exact counts of the unmatched shifts. -/

namespace HarmoniousTrees.Compact

structure ChildPacking {A : Type*} (left right : List A) where
  pairs : List (A × A)
  leftRest : List A
  rightRest : List A
  left_perm : ((pairs.map Prod.fst) ++ leftRest).Perm left
  right_perm : ((pairs.map Prod.snd) ++ rightRest).Perm right
  left_or_right_empty : leftRest = [] ∨ rightRest = []

def maximalChildPacking {A : Type*} (left right : List A) : ChildPacking left right := by
  let n := min left.length right.length
  let first := left.take n
  let second := right.take n
  let pairs := first.zip second
  have hFirst : first.length = n := by simp [first, n]
  have hSecond : second.length = n := by simp [second, n]
  have hRow : pairs.map Prod.fst = first := List.map_fst_zip (hFirst.trans hSecond.symm).le
  have hCol : pairs.map Prod.snd = second := List.map_snd_zip (hSecond.trans hFirst.symm).le
  refine ⟨pairs, left.drop n, right.drop n, ?_, ?_, ?_⟩
  · rw [hRow]
    exact List.Perm.of_eq (List.take_append_drop _ _)
  · rw [hCol]
    exact List.Perm.of_eq (List.take_append_drop _ _)
  · unfold n
    by_cases h : left.length ≤ right.length
    · exact Or.inl (by simp [Nat.min_eq_left h])
    · exact Or.inr (by simp [Nat.min_eq_right (Nat.le_of_not_ge h)])

namespace ChildPacking

variable {A : Type*} {left right : List A} (packing : ChildPacking left right)

theorem remainder_difference :
    (packing.leftRest.length : ℤ) - packing.rightRest.length = (left.length : ℤ) - right.length := by
  have hL := packing.left_perm.length_eq
  have hR := packing.right_perm.length_eq
  simp only [List.length_append, List.length_map] at hL hR
  omega

theorem nonnegative_side_only (hOrder : right.length ≤ left.length) : packing.rightRest = [] := by
  rcases packing.left_or_right_empty with h | h
  · have hDiff := packing.remainder_difference
    rw [h] at hDiff
    have hEmpty : packing.rightRest.length = 0 := by simp at hDiff; omega
    exact List.length_eq_zero_iff.mp hEmpty
  · exact h

private theorem sum_constant (xs : List A) (a : ℤ) : (xs.map (fun _ => a)).sum = xs.length * a := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Nat.cast_add]; ring

/-- The unmatched arrows carry exactly the weighted difference, including
when the two parents first reserve equal numbers of leaves. -/
theorem remainder_shift (a : ℤ) :
    (packing.leftRest.map (fun _ => a)).sum + (packing.rightRest.map (fun _ => -a)).sum =
      a * ((left.length : ℤ) - right.length) := by
  rw [sum_constant, sum_constant, ← packing.remainder_difference]
  ring

end ChildPacking

structure ProviderChildPacking {A : Type*} (leftCore leftLeaf rightCore rightLeaf : List A) where
  packing : ChildPacking (leftCore ++ leftLeaf) (rightCore ++ rightLeaf)
  leftCore_paired : ∀ x ∈ leftCore, ∃ y ∈ rightLeaf, (x, y) ∈ packing.pairs
  rightCore_paired : ∀ y ∈ rightCore, ∃ x ∈ leftLeaf, (x, y) ∈ packing.pairs
  leftRest_leaf : ∀ x ∈ packing.leftRest, x ∈ leftLeaf
  rightRest_leaf : ∀ x ∈ packing.rightRest, x ∈ rightLeaf

/-- Match all core children to distinct leaves on the opposite side first,
then pair as many of the remaining leaves as possible. -/
def providerChildPacking {A : Type*} (leftCore leftLeaf rightCore rightLeaf : List A)
    (hLeft : leftCore.length ≤ rightLeaf.length) (hRight : rightCore.length ≤ leftLeaf.length) :
    ProviderChildPacking leftCore leftLeaf rightCore rightLeaf := by
  let leftChosen := leftLeaf.take rightCore.length
  let rightChosen := rightLeaf.take leftCore.length
  let leftRemaining := leftLeaf.drop rightCore.length
  let rightRemaining := rightLeaf.drop leftCore.length
  let fromLeft := leftCore.zip rightChosen
  let fromRight := leftChosen.zip rightCore
  let remainingPacking := maximalChildPacking leftRemaining rightRemaining
  have hL : leftChosen.length = rightCore.length := by simp [leftChosen, Nat.min_eq_left hRight]
  have hR : rightChosen.length = leftCore.length := by simp [rightChosen, Nat.min_eq_left hLeft]
  have hLL : fromLeft.map Prod.fst = leftCore := List.map_fst_zip hR.ge
  have hLR : fromLeft.map Prod.snd = rightChosen := List.map_snd_zip hR.le
  have hRL : fromRight.map Prod.fst = leftChosen := List.map_fst_zip hL.le
  have hRR : fromRight.map Prod.snd = rightCore := List.map_snd_zip hL.ge
  let packing : ChildPacking (leftCore ++ leftLeaf) (rightCore ++ rightLeaf) :=
    { pairs := fromLeft ++ fromRight ++ remainingPacking.pairs
      leftRest := remainingPacking.leftRest
      rightRest := remainingPacking.rightRest
      left_perm := by
        simp only [List.map_append, hLL, hRL, List.append_assoc]
        simpa only [List.append_assoc, leftChosen, leftRemaining, List.take_append_drop] using
          List.Perm.append_left (leftCore ++ leftChosen) remainingPacking.left_perm
      right_perm := by
        simp only [List.map_append, hLR, hRR, List.append_assoc]
        refine ((List.perm_append_comm_assoc _ _ _).trans ?_)
        simpa only [List.append_assoc, rightChosen, rightRemaining, List.take_append_drop] using
          List.Perm.append_left (rightCore ++ rightChosen) remainingPacking.right_perm
      left_or_right_empty := remainingPacking.left_or_right_empty }
  refine ⟨packing, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [← hLL] at hx
    obtain ⟨⟨u, y⟩, h, rfl⟩ := List.mem_map.mp hx
    refine ⟨y, List.mem_of_mem_take (List.of_mem_zip h).2, ?_⟩
    exact List.mem_append_left _ (List.mem_append_left _ h)
  · intro y hy
    rw [← hRR] at hy
    obtain ⟨⟨x, v⟩, h, rfl⟩ := List.mem_map.mp hy
    refine ⟨x, List.mem_of_mem_take (List.of_mem_zip h).1, ?_⟩
    exact List.mem_append_left _ (List.mem_append_right _ h)
  · intro x hx
    exact List.mem_of_mem_drop (remainingPacking.left_perm.mem_iff.mp (List.mem_append_right _ hx))
  · intro x hx
    exact List.mem_of_mem_drop (remainingPacking.right_perm.mem_iff.mp (List.mem_append_right _ hx))

end HarmoniousTrees.Compact
