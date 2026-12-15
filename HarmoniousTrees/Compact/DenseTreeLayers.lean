module

public import HarmoniousTrees.Compact.DenseLevelEdges
public import HarmoniousTrees.Compact.DenseStarRoom
public import HarmoniousTrees.Compact.MissingVertex
public import HarmoniousTrees.Compact.DenseSmallCore

@[expose] public section

/-! Layer the full tree before dropping the withheld vertices. Including their retained neighbours in the core keeps every required parent available. -/

open Finset Filter
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {r : V} {M : ℕ}

def highDegree (T : SimpleGraph V) [DecidableRel T.Adj] (M : ℕ) :=
  univ.filter fun v => M < T.degree v

theorem highDegree_bound (hT : T.IsTree) (M : ℕ) :
    (highDegree T M).card*M ≤ 2*Fintype.card V := by
  letI : Nonempty V := hT.connected.nonempty
  have hCard : T.edgeFinset.card ≤ Fintype.card V := by
    have h := hT.isAcyclic.ncard_edgeSet_add_one_le_card
    rw [← Set.ncard_coe_finset,SimpleGraph.coe_edgeFinset,← Nat.card_eq_fintype_card]
    omega
  calc
    _ = ∑ _ ∈ highDegree T M, M := by simp
    _ ≤ ∑ v ∈ highDegree T M, T.degree v := sum_le_sum fun _ h => (mem_filter.mp h).2.le
    _ ≤ ∑ v, T.degree v := sum_le_sum_of_subset (subset_univ _)
    _ = _ := T.sum_degrees_eq_twice_card_edges
    _ ≤ _ := Nat.mul_le_mul_left _ hCard

structure TreeLayers (T : SimpleGraph V) [DecidableRel T.Adj] (r : V) (M : ℕ) where
  parent : V → Option V
  root : parent r = none
  parent_exists : ∀ v, v ≠ r → ∃ u, parent v = some u
  adjacent : ∀ v u, parent v = some u → T.Adj v u
  distance : ∀ v u, parent v = some u → T.dist u r + 1 = T.dist v r
  edges : ∀ u v, T.Adj u v → parent u = some v ∨ parent v = some u
  core : Finset V
  marked : highDegree T M ⊆ core
  root_mem : r ∈ core
  level : V → ℕ
  bound : ∀ v, level v < M
  zero : ∀ v, level v = 0 ↔ v ∈ core
  succ : ∀ v u, v ∉ core → parent v = some u → level v = level u+1
  closed : ∀ u ∉ core, (markedChildren parent core u).card ≤ 1

set_option maxHeartbeats 600000 in
theorem build_tree_layers (hT : T.IsTree) (r : V) (forced : Finset V) (hM : 0 < M) :
    ∃ L : TreeLayers T r M, forced ⊆ L.core ∧
      L.core.card ≤ 2*((highDegree T M).card + forced.card + 1 + Fintype.card V/M) := by
  let O := RootedOrientation.ofTree hT r
  let parent (v : V) := if h : v ≠ r then some (O.parent ⟨v,h⟩) else none
  have hRoot : parent r = none := by simp [parent]
  have hSome (v) (hv : v ≠ r) : parent v = some (O.parent ⟨v,hv⟩) := by simp [parent,hv]
  have hp (v u) (he : parent v = some u) : T.Adj v u ∧ T.dist u r + 1 = T.dist v r := by
    have hv : v ≠ r := by rintro rfl; rw [hRoot] at he; contradiction
    have hu := Option.some.inj ((hSome _ hv).symm.trans he)
    rw [← hu]
    exact ⟨O.adjacent ⟨v,hv⟩,O.parentDistance ⟨v,hv⟩⟩
  have hE (u v) (he : T.Adj u v) : parent u = some v ∨ parent v = some u := by
    obtain ⟨w,hw,_⟩ := O.edge_is_parent_edge hT (⟨s(u,v),he⟩ : T.edgeSet)
    have h : s(w.val,O.parent w) = s(u,v) := congrArg Subtype.val hw
    rcases (Sym2.mk_eq_mk_iff (p := (w.val,O.parent w)) (q := (u,v))).mp h with h|h
    · have hx : w.val = u := congrArg Prod.fst h
      have hy : O.parent w = v := congrArg Prod.snd h
      rw [← hx,← hy]
      exact .inl (hSome w.val w.property)
    · have hx : w.val = v := congrArg Prod.fst h
      have hy : O.parent w = u := congrArg Prod.snd h
      rw [← hx,← hy]
      exact .inr (hSome w.val w.property)
  have hrank (v u : V) (he : parent v = some u) : T.dist u r < T.dist v r := (hp v u he).2.le
  let roots := univ.filter fun v => parent v = none
  have hr : r ∈ roots := mem_filter.mpr ⟨mem_univ _,hRoot⟩
  have hOne : roots.card ≤ 1 := by
    have hSub : roots ⊆ {r} := by
      intro v hv
      rw [mem_singleton]
      by_contra h
      have he := (mem_filter.mp hv).2
      rw [hSome v h] at he
      contradiction
    exact (card_le_card hSub).trans_eq (card_singleton _)
  obtain ⟨S,level,hBase,hSize,hL,hZ,hSucc,hClose,_⟩ :=
    exists_dense_forest_layers parent (fun v => T.dist v r) hrank (highDegree T M ∪ forced) hM
  refine ⟨⟨parent,hRoot,fun v hv => ⟨_,hSome v hv⟩,fun v u h => (hp v u h).1,
    fun v u h => (hp v u h).2,hE,S,fun _ h => hBase (mem_union_left _ (mem_union_left _ h)),
    hBase (mem_union_right _ hr),level,hL,hZ,hSucc,hClose⟩,
    fun _ h => hBase (mem_union_left _ (mem_union_right _ h)),?_⟩
  exact hSize.trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right
    (Nat.add_le_add (card_union_le _ _) hOne) _))

end

end HarmoniousTrees.CompactDense
