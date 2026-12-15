module

public import HarmoniousTrees.TwoHubQuota
public import HarmoniousTrees.ResidualLeafRoutes

@[expose] public section

/-! Complete the two-hub rainbow labelling from its integer flow and the actual leaf quotas. -/

namespace HarmoniousTrees

open TwoShift

variable {V : Type*} {G : SimpleGraph V}

private theorem int_cast_edge_sum (n : ℕ) (label : V → ℤ) (e : Sym2 V) :
    edgeSum (fun v => (label v : ZMod n)) e = (edgeSum label e : ℤ) := by
  refine e.inductionOn ?_
  intro u v
  simp

/-- Complete an integer allocation near zero by choosing a cyclic cut and assigning the
free rows at the two hubs. -/
theorem rainbow_of_two_hub_integer_flow [Finite V] {n : ℕ} [NeZero n] (hCard : Nat.card V = n)
    (left right : Set V) (hDisj : Disjoint left right)
    (first second : ((left ∪ right)ᶜ : Set V))
    (hLeft : ∀ v : left, IsLeafAt G v.val first.val) (hRight : ∀ v : right, IsLeafAt G v.val second.val)
    (old : ((left ∪ right)ᶜ : Set V) → ℤ) (hInj : Function.Injective old)
    (hOld : HasDistinctEdgeSums (G.induce ((left ∪ right)ᶜ)) old)
    (hZero : old first = 0) (hOne : old second = 1) (radius : ℤ) (hRadius : 0 ≤ radius)
    (direction : ℤ → Bool)
    (flow : BoundedIntegerFlow radius (Set.range old)
      (Set.range (fun e : (G.induce ((left ∪ right)ᶜ)).edgeSet => edgeSum old e.val)) direction)
    (hQLeft : 3 * radius + 3 ≤ (left.ncard : ℤ)) (hQRight : 3 * radius + 3 ≤ (right.ncard : ℤ)) :
    ∃ label : V → ZMod n, IsRainbowBijection G label := by
  classical
  let R := Set.range old
  let C := Set.range (fun e : (G.induce ((left ∪ right)ᶜ)).edgeSet => edgeSum old e.val)
  have hBoth : left.ncard + right.ncard ≤ n := by
    rw [← Set.ncard_union_eq hDisj, ← hCard, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _)
  have hBoth' : (left.ncard : ℤ) + (right.ncard : ℤ) ≤ n := by exact_mod_cast hBoth
  have hQOther : 3 * radius + 3 ≤ (n : ℤ) - right.ncard := by omega
  obtain ⟨cut, cyclic, hCyclic, hCount⟩ := flow.choose_cut hRadius right.ncard hQRight hQOther
  let reduce (v : ((left ∪ right)ᶜ : Set V)) : ZMod n := old v
  let R' := Set.range reduce
  let C' := insert (cut : ZMod n) ((fun a : ℤ => (a : ZMod n)) '' C)
  have hRange : (fun a : ℤ => (a : ZMod n)) '' R = R' := by
    exact (Set.range_comp (fun a : ℤ => (a : ZMod n)) old).symm
  have hFlow' : BinaryFlow (1 : ZMod n) R' C' cyclic := by
    rw [← hRange]
    exact hCyclic
  have hCountRight : Nat.card {x : (R'ᶜ : Set (ZMod n)) // cyclic x.val = true} = right.ncard := by
    rw [← hRange]
    exact hCount
  have hCastInj : Set.InjOn (fun a : ℤ => (a : ZMod n)) (Set.Icc (-radius) radius) := by
    intro a ha b hb he
    have hWidth : radius + 1 - (-radius) ≤ (n : ℤ) := by omega
    have hSpan : (b - a).natAbs < (n : ℤ).natAbs := by
      simpa using int_span_of_Ico (lo := -radius) (hi := radius + 1)
        ⟨hb.1, hb.2.trans_lt (by omega)⟩ ⟨ha.1, ha.2.trans_lt (by omega)⟩ hWidth
    have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b n).mp he
    exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hSpan)).symm
  have hInj' : Function.Injective reduce := fun u v h =>
    hInj (hCastInj (flow.rows ⟨u, rfl⟩) (flow.rows ⟨v, rfl⟩) h)
  have hDistinct' : HasDistinctEdgeSums (G.induce ((left ∪ right)ᶜ)) reduce := by
    intro e he f hf h
    apply hOld he hf
    apply hCastInj (flow.cols ⟨⟨e, he⟩, rfl⟩) (flow.cols ⟨⟨f, hf⟩, rfl⟩)
    simpa only [reduce, int_cast_edge_sum] using h
  have hUsed (e : (G.induce ((left ∪ right)ᶜ)).edgeSet) : edgeSum reduce e.val ∈ C' := by
    apply Set.mem_insert_of_mem
    exact ⟨edgeSum old e.val, ⟨e, rfl⟩, (int_cast_edge_sum n old e.val).symm⟩
  have hUnused : (R'ᶜ : Set (ZMod n)).ncard = left.ncard + right.ncard := by
    have h₁ := Set.ncard_compl_add_ncard R'
    have h₂ := Set.ncard_compl_add_ncard (left ∪ right)
    have hR : ((left ∪ right)ᶜ : Set V).ncard = R'.ncard := Nat.card_congr (Equiv.ofInjective reduce hInj')
    rw [Nat.card_eq_fintype_card, ZMod.card] at h₁
    rw [hCard, Set.ncard_union_eq hDisj] at h₂
    omega
  let GoesRight : Set (R'ᶜ : Set (ZMod n)) := {x | cyclic x.val = true}
  have hSplit := Set.ncard_compl_add_ncard GoesRight
  have hComplement : GoesRightᶜ = {x | cyclic x.val = false} := by
    ext x
    cases hx : cyclic x.val <;> simp [GoesRight, hx]
  have hCountLeft : Nat.card {x : (R'ᶜ : Set (ZMod n)) // cyclic x.val = false} = left.ncard := by
    rw [hComplement, show GoesRight.ncard = right.ncard from hCountRight] at hSplit
    change _ + _ = (R'ᶜ : Set (ZMod n)).ncard at hSplit
    rw [hUnused] at hSplit
    exact Nat.add_right_cancel hSplit
  obtain ⟨label, hLabel, _⟩ := rainbow_of_two_hub_flow left right hDisj first second hLeft hRight
    reduce hInj' hDistinct' 1 (by simp [reduce, hZero]) (by simp [reduce, hOne]) C' hUsed cyclic hFlow'
    hCountLeft.symm hCountRight.symm
  exact ⟨label, hLabel⟩

end HarmoniousTrees
