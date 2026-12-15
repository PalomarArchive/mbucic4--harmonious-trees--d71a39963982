module

public import HarmoniousTrees.Main
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

@[expose] public section

/-! The induced subtree used by a two-hub seed consists exactly of the hub
path and the initial segment of the chosen attached branch. -/

namespace HarmoniousTrees.TwoShift

variable {V : Type*} {G : SimpleGraph V} {g b a t : V}

def seedVertices (p : G.Walk g b) (q : G.Walk a t) : Set V :=
  {w | w ∈ p.support ++ q.support.tail}

theorem hub_mem_seedVertices_left (p : G.Walk g b) (q : G.Walk a t) : g ∈ seedVertices p q :=
  List.mem_append_left _ p.start_mem_support

theorem hub_mem_seedVertices_right (p : G.Walk g b) (q : G.Walk a t) : b ∈ seedVertices p q :=
  List.mem_append_left _ p.end_mem_support

theorem branch_support_subset_seedVertices (p : G.Walk g b) (q : G.Walk a t) (ha : a ∈ p.support)
    {w : V} (hw : w ∈ q.support) : w ∈ seedVertices p q := by
  rw [← q.cons_tail_support] at hw
  exact (List.mem_cons.mp hw).elim (fun he => List.mem_append_left _ (he.symm ▸ ha))
    (List.mem_append_right _)

private theorem seed_tour_support [DecidableEq V] (p : G.Walk g b) (q : G.Walk a t) (ha : a ∈ p.support) :
    {w | w ∈ (p.append (p.reverse.append ((p.takeUntil a ha).append q))).support} =
      seedVertices p q := by
  ext w
  change w ∈ _ ↔ w ∈ p.support ++ q.support.tail
  simp only [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
    List.mem_reverse, List.mem_append]
  constructor
  · rintro (hp | hp | hpre | hq)
    · exact Or.inl hp
    · exact Or.inl hp
    · exact Or.inl (p.support_takeUntil_subset_support ha hpre)
    · exact List.mem_append.mp (branch_support_subset_seedVertices p q ha hq)
  · rintro (hp | hq)
    · exact Or.inl hp
    · exact Or.inr (Or.inr (Or.inr (List.tail_subset _ hq)))

theorem seedVertices_isTree (hG : G.IsAcyclic)
    (p : G.Walk g b) (q : G.Walk a t) (ha : a ∈ p.support) :
    (G.induce (seedVertices p q)).IsTree := by
  classical
  let tour := p.append (p.reverse.append ((p.takeUntil a ha).append q))
  have hConn : (G.induce (seedVertices p q)).Connected :=
    seed_tour_support p q ha ▸ tour.connected_induce_support
  exact { hConn with isAcyclic := hG.induce _ }

/-- Acyclicity forbids any additional edges once the selected path and branch
together connect every selected vertex. -/
theorem seedVertices_adj_iff (hG : G.IsAcyclic)
    (p : G.Walk g b) (q : G.Walk a t) (ha : a ∈ p.support) (u v : seedVertices p q) :
    (G.induce (seedVertices p q)).Adj u v ↔ s(u.val, v.val) ∈ p.edges ++ q.edges := by
  classical
  let edges : Set (Sym2 V) := {e | e ∈ p.edges ++ q.edges}
  let H := SimpleGraph.fromEdgeSet edges
  have hEdges : edges ⊆ G.edgeSet := by
    intro e he
    exact (List.mem_append.mp he).elim (fun hp => p.edges_subset_edgeSet hp)
      (fun hq => q.edges_subset_edgeSet hq)
  have hLe : H ≤ G :=
    (SimpleGraph.fromEdgeSet_le (G := G) (s := edges)).mpr (Set.sdiff_subset.trans hEdges)
  let approach := p.takeUntil a ha
  let tour := p.append (p.reverse.append (approach.append q))
  have hTourEdges (e : Sym2 V) (he : e ∈ tour.edges) : e ∈ H.edgeSet := by
    simp only [tour, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse,
      List.mem_append, List.mem_reverse] at he
    have hIn : e ∈ edges := by
      rcases he with hp | hp | hpre | hq
      · exact List.mem_append_left _ hp
      · exact List.mem_append_left _ hp
      · exact List.mem_append_left _ (p.edges_takeUntil_subset_edges ha hpre)
      · exact List.mem_append_right _ hq
    change e ∈ (SimpleGraph.fromEdgeSet edges).edgeSet
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨hIn, G.not_isDiag_of_mem_edgeSet (hEdges hIn)⟩
  have hTourSites : {w | w ∈ tour.support} = seedVertices p q := seed_tour_support p q ha
  let covered := tour.transfer H hTourEdges
  have hCovered : {w | w ∈ covered.support} = seedVertices p q := by
    simpa only [covered, SimpleGraph.Walk.support_transfer] using hTourSites
  have hConn : (H.induce (seedVertices p q)).Connected := hCovered ▸ covered.connected_induce_support
  have hLe' : H.induce (seedVertices p q) ≤ G.induce (seedVertices p q) := by
    intro x y h
    exact hLe h
  have hTree : (G.induce (seedVertices p q)).IsTree :=
    { hConn.mono hLe' with isAcyclic := hG.induce _ }
  have hEq : H.induce (seedVertices p q) = G.induce (seedVertices p q) :=
    (SimpleGraph.isTree_iff_minimal_connected.mp hTree).eq_of_le hConn hLe'
  rw [← hEq]
  change H.Adj u.val v.val ↔ _
  rw [SimpleGraph.fromEdgeSet_adj]
  exact ⟨fun he => he.1, fun h => ⟨h, (G.mem_edgeSet.mp (hEdges h)).ne⟩⟩

end HarmoniousTrees.TwoShift
