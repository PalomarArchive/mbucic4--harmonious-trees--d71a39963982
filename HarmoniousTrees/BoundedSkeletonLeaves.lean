module

public import HarmoniousTrees.BoundedSkeletonApply
public import HarmoniousTrees.BoundedSkeletonGraph

@[expose] public section

/-!
Apply the coded skeleton routing directly to the induced nonleaf tree and its
available direct leaves.
-/

namespace HarmoniousTrees.BoundedSkeletonResidues

/-- The direct leaves at the auxiliary hubs realize the disjoint skeleton rays
whenever their counts exceed the fixed interval bound. -/
theorem exists_skeleton_routed_labels {V : Type*} [Finite V] {G : SimpleGraph V} {n : ℕ}
    (hTree : G.IsTree) (g u v : skeletonVertices G) (hgu : g ≠ u) (hgv : g ≠ v) (huv : u ≠ v)
    (hCard : Nat.card (skeletonVertices G) = n + 3)
    (hCountU : (8 * modA n + modA n * modB n + 1).toNat ≤ (leafNeighbours G u.val).ncard)
    (hCountV : (8 * modA n + modA n * modB n + 1).toNat ≤ (leafNeighbours G v.val).ncard) :
    ∃ e : skeletonVertices G ≃ Vertex n, e g = .hub ∧ e u = .u ∧ e v = .v ∧
      let H := (G.induce (skeletonVertices G)).map e
      let old := Vertex.label n ∘ e
      ∃ R : IntegerRayRouting.Routing (modA n) (modB n) (starts H) (targets H) 0
        (8 * modA n + modA n * modB n) (occupied H),
        ∃ chosen : Fin R.arrows.length ↪ V,
          (∀ i, IsLeafAt G (chosen i) u.val ∨ IsLeafAt G (chosen i) v.val) ∧
          Nonempty (IntegerRayRouting.RoutedLabels G (skeletonVertices G) old (gap H) R chosen) := by
  obtain ⟨e, heG, heU, heV⟩ := exists_vertex_coding g u v hgu hgv huv hCard
  let leavesU := directLeavesFinset G u.val
  let leavesV := directLeavesFinset G v.val
  have hU (w) (hw : w ∈ leavesU) : IsLeafAt G w u.val ∧ w ∉ skeletonVertices G :=
    ⟨mem_directLeavesFinset.mp hw, leaf_outside_skeleton (mem_directLeavesFinset.mp hw)⟩
  have hV (w) (hw : w ∈ leavesV) : IsLeafAt G w v.val ∧ w ∉ skeletonVertices G :=
    ⟨mem_directLeavesFinset.mp hw, leaf_outside_skeleton (mem_directLeavesFinset.mp hw)⟩
  have hULength : (8 * modA n + modA n * modB n + 1).toNat ≤ leavesU.card := by
    simpa only [leavesU, directLeavesFinset_card] using hCountU
  have hVLength : (8 * modA n + modA n * modB n + 1).toNat ≤ leavesV.card := by
    simpa only [leavesV, directLeavesFinset_card] using hCountV
  obtain ⟨R, chosen, hChosen, hLabels⟩ := exists_routed_labels_of_equiv G (skeletonVertices G)
    (skeleton_isTree hTree g.property) e u v heU heV leavesU leavesV hU hV hULength hVLength
  refine ⟨e, heG, heU, heV, R, chosen, fun i => ?_, hLabels⟩
  exact (hChosen i).elim (fun h => Or.inl (mem_directLeavesFinset.mp h))
    (fun h => Or.inr (mem_directLeavesFinset.mp h))

end HarmoniousTrees.BoundedSkeletonResidues
