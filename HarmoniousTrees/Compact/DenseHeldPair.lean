module

public import HarmoniousTrees.Compact.DenseTreeParents
public import HarmoniousTrees.Compact.DensePathHeldStep

@[expose] public section

/-! Choose the two held leaves before constructing the levels, so that their parents can be included in the core. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]

structure HeldPair (T : SimpleGraph V) where
  v : V
  w : V
  a : V
  b : V
  first : IsLeafAt T v a
  second : IsLeafAt T w b
  different : w ≠ v
  left : a ∈ skeletonVertices T
  right : b ∈ skeletonVertices T

theorem choose_held_pair (hT : T.IsTree) [Nontrivial V] (root : skeletonVertices T) :
    Nonempty (HeldPair T) := by
  let leaves := univ.filter (fun v => T.degree v = 1)
  have hEdges : T.edgeFinset.card+1=Fintype.card V := by
    rw [← Set.ncard_coe_finset,SimpleGraph.coe_edgeFinset]
    simpa only [Nat.card_eq_fintype_card] using hT.ncard_edgeSet_add_one
  have hDegree (v) : 0 < T.degree v :=
    (T.degree_pos_iff_exists_adj v).mpr (hT.connected.preconnected.exists_adj_of_nontrivial v)
  have hSum : 2*Fintype.card V ≤ 2*T.edgeFinset.card + leaves.card := by
    calc
      2*Fintype.card V = ∑ _ : V, (2:ℕ) := by simp [mul_comm]
      _ ≤ ∑ v, (T.degree v + if T.degree v = 1 then 1 else 0) := by
        apply sum_le_sum
        intro v _
        have := hDegree v
        split <;> omega
      _ = _ := by rw [sum_add_distrib,T.sum_degrees_eq_twice_card_edges,← sum_filter]; simp [leaves]
  have hLeaf (v) (hv : v ∈ leaves) : ∃ a ∈ skeletonVertices T, IsLeafAt T v a := by
    apply outside_skeleton_leaf_at_skeleton hT.connected root.property
    rw [skeletonVertices,Set.mem_setOf_eq,not_not,← Set.ncard_le_one_iff_subsingleton,T.ncard_neighborSet]
    exact (mem_filter.mp hv).2.le
  obtain ⟨v,hv,w,hw,he⟩ := one_lt_card.mp (show 1 < leaves.card by omega)
  obtain ⟨a,ha,hv'⟩ := hLeaf _ hv
  obtain ⟨b,hb,hw'⟩ := hLeaf _ hw
  exact ⟨⟨v,w,a,b,hv',hw',he.symm,ha,hb⟩⟩

namespace HeldPair

variable (H : HeldPair T)

def keep := ({H.v,H.w} : Finset V)

def forced := ({H.a,H.b} : Finset V)

theorem forced_size : H.forced.card ≤ 2 := (card_insert_le _ _).trans_eq (by simp)

theorem not_held {u} (hu : u ∈ skeletonVertices T) : u ∉ H.keep := by
  intro h
  rcases mem_insert.mp h with he|he
  · exact leaf_outside_skeleton H.first (he ▸ hu)
  · exact leaf_outside_skeleton H.second (mem_singleton.mp he ▸ hu)

theorem not_two {u} (hu : T.degree u=2) : u ∉ H.keep := by
  intro h
  rcases mem_insert.mp h with rfl|h
  · rw [PathDraw.pendant_degree H.first] at hu; contradiction
  · rw [mem_singleton.mp h,PathDraw.pendant_degree H.second] at hu; contradiction

end HeldPair

end

end HarmoniousTrees.CompactDense
