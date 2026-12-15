module

public import HarmoniousTrees.Compact.ExactCharge
public import HarmoniousTrees.Compact.ExactBlockAssembly

@[expose] public section

/-! Add charges across disjoint fresh pieces. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

open DenseExact HallPaige

variable {G J : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq J]

theorem blockCharge_tripleUnion (indices : Finset J) (pieces : J → Triple G)
    (hDisj : ∀ i, Set.PairwiseDisjoint (indices : Set J) (fun j => pieces j i)) :
    blockCharge (tripleUnion indices pieces) = ∑ j ∈ indices, blockCharge (pieces j) := by
  classical
  induction indices using Finset.induction_on with
  | empty =>
    rw [sum_empty,blockCharge_eq]
    simp [tripleUnion]
  | @insert j prior hj ih =>
    have hPrior (i : Fin 3) : Set.PairwiseDisjoint (prior : Set J) (fun j => pieces j i) :=
      fun x hx y hy hne => hDisj i (mem_insert_of_mem hx) (mem_insert_of_mem hy) hne
    have hFresh (i : Fin 3) : Disjoint (pieces j i) (tripleUnion prior pieces i) := by
      apply disjoint_left.mpr
      intro x hx hUsed
      obtain ⟨k,hk,hx'⟩ := mem_biUnion.mp hUsed
      exact disjoint_left.mp (hDisj i (mem_insert_self _ _) (mem_insert_of_mem hk)
        (fun h : j=k => hj (h.symm ▸ hk))) hx hx'
    have hSet : tripleUnion (insert j prior) pieces = (fun i => pieces j i ∪ tripleUnion prior pieces i) := by
      funext i
      exact biUnion_insert
    rw [hSet,blockCharge_union hFresh,ih hPrior,sum_insert hj]

theorem balanced_union_from_opposite_charge (A B : Triple G) (hDisj : ∀ i, Disjoint (A i) (B i))
    (hOpposite : blockCharge A = -blockCharge B) :
    BalancedZero (fun i => A i ∪ B i) := by
  apply (balanced_iff_charge_zero _).mpr
  rw [blockCharge_union hDisj,hOpposite,neg_add_cancel]

theorem balanced_piece_union (indices : Finset J) (pieces : J → Triple G)
    (hDisj : ∀ i, Set.PairwiseDisjoint (indices : Set J) (fun j => pieces j i))
    (hZero : (∑ j ∈ indices, blockCharge (pieces j)) = 0) :
    BalancedZero (tripleUnion indices pieces) :=
  (balanced_iff_charge_zero _).mpr ((blockCharge_tripleUnion indices pieces hDisj).trans hZero)

end HarmoniousTrees.CompactDense
