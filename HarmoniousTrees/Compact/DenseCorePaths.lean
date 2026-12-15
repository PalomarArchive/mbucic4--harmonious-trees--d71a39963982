module

public import HarmoniousTrees.Compact.DenseSegmentPacking
public import HarmoniousTrees.Compact.DenseDegreeCounts
public import HarmoniousTrees.BoundedSkeletonGraph
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

/-! The nonleaf core has enough disjoint nine-vertex intervals when there are few leaf parents. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

open Compact

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
  [Fintype (skeletonVertices T)]

def denseLeafParents : Finset (skeletonVertices T) :=
  univ.filter fun v => ∃ w, IsLeafAt T w v.val

theorem core_degree_eq_of_not_leaf_parent (hT : T.IsTree) (v : skeletonVertices T)
    (hv : v ∉ denseLeafParents T) : (T.induce (skeletonVertices T)).degree v = T.degree v.val := by
  have hInside : T.neighborSet v.val ⊆ skeletonVertices T := by
    intro w hw
    by_contra h
    obtain ⟨p,_,hp⟩ := outside_skeleton_leaf_at_skeleton hT.connected v.property h
    have hEq := hp.2 _ (show T.Adj v.val w from hw).symm
    exact hv (mem_filter.mpr ⟨mem_univ _,⟨w,hEq.symm ▸ hp⟩⟩)
  let e : (T.induce (skeletonVertices T)).neighborSet v ≃ T.neighborSet v.val :=
    ⟨fun w => ⟨w.val.val,w.property⟩,fun w => ⟨⟨w.val,hInside w.property⟩,w.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [← SimpleGraph.ncard_neighborSet,← SimpleGraph.ncard_neighborSet]
  exact Nat.card_congr e

private theorem skeleton_degree_ge_two (v : skeletonVertices T) : 2 ≤ T.degree v.val := by
  by_contra! h
  apply v.property
  rw [← Set.ncard_le_one_iff_subsingleton,T.ncard_neighborSet]
  omega

theorem pack_dense_core_paths (hT : T.IsTree) (root : skeletonVertices T) (k : ℕ)
    (hRoom : 81*k+50*((denseLeafParents T).card+1) ≤ Fintype.card (skeletonVertices T)) :
    let U := T.induce (skeletonVertices T)
    let P := ParentDepth.ofTree (skeleton_isTree hT root.property) root
    ∃ ends : Finset (skeletonVertices T), ends.card=k ∧ P.admissibleEnds 8 ends ∧
      ∀ v ∈ ends, ∀ w ∈ P.segment 8 v, U.degree w=2 ∧ T.degree w.val=2 ∧ w ≠ root := by
  intro U P
  let S := skeletonVertices T
  let L := denseLeafParents T
  have hTree : U.IsTree := skeleton_isTree hT root.property
  have hSCard : 1 < Fintype.card S := by change _ ≤ Fintype.card S at hRoom; omega
  letI : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp hSCard
  have hPositive (v : S) : 1 ≤ U.degree v :=
    (U.degree_pos_iff_exists_adj v).mpr (hTree.connected.preconnected.exists_adj_of_nontrivial v)
  have hTreeCard : U.edgeFinset.card+1=Fintype.card S := by
    simpa only [← Set.ncard_coe_finset,SimpleGraph.coe_edgeFinset,Nat.card_eq_fintype_card]
      using hTree.ncard_edgeSet_add_one
  have hSum : (∑ v : S, U.degree v)+2=2*Fintype.card S := by
    rw [U.sum_degrees_eq_twice_card_edges]
    omega
  let leaf := (univ : Finset S).filter (fun v => U.degree v=1)
  let branch := (univ : Finset S).filter (fun v => 3 ≤ U.degree v)
  have hLeaf : leaf.card ≤ L.card := by
    apply card_le_card
    intro v hv
    by_contra hn
    have hCore := (mem_filter.mp hv).2
    rw [core_degree_eq_of_not_leaf_parent T hT v hn] at hCore
    have := skeleton_degree_ge_two T v
    omega
  obtain ⟨hBranch,hDegSum⟩ := one_degree_controls_branching (V := S) (fun v : S => U.degree v) hPositive hSum
  let good := (univ : Finset S).filter fun v => v ≠ root ∧ U.degree v=2 ∧ v ∉ L
  let bad : Finset S := goodᶜ
  have hPart : bad.card+good.card=Fintype.card S := card_compl_add_card good
  have hBad : bad.card ≤ 2*L.card+1 := by
    have hCover : bad ⊆ insert root (L ∪ branch) := by
      intro v hv
      by_contra! hh
      simp only [mem_insert,mem_union,not_or] at hh
      have hvL : v ∉ L := hh.2.1
      have hLow : U.degree v ≤ 2 := by
        by_contra! h
        exact hh.2.2 (mem_filter.mpr ⟨mem_univ _,h⟩)
      have hHigh := skeleton_degree_ge_two T v
      rw [← core_degree_eq_of_not_leaf_parent T hT v hvL] at hHigh
      exact (mem_compl.mp hv) (mem_filter.mpr ⟨mem_univ _,hh.1,le_antisymm hLow hHigh,hvL⟩)
    have hUnion := (card_insert_le root (L ∪ branch)).trans (Nat.add_le_add_right (card_union_le L branch) 1)
    have hCount := (card_le_card hCover).trans hUnion
    change branch.card+2 ≤ leaf.card at hBranch
    omega
  have hRoot : root ∉ good := fun h => (mem_filter.mp h).2.1 rfl
  let O := RootedOrientation.ofTree (skeleton_isTree hT root.property) root
  have hParent (v : S) (hv : v ≠ root) : P.parent v = O.parent ⟨v,hv⟩ := by
    simp only [P,ParentDepth.ofTree,dite_eq_left hv,O]
  have hAdj (v : S) (hv : v ≠ root) : U.Adj v (P.parent v) := by
    rw [hParent v hv]
    exact O.adjacent ⟨v,hv⟩
  have hChild (u : S) (hu : u ∈ good) (v : S) (hv : v ∈ good) (w : S) (hw : w ∈ good)
      (hvu : P.parent v=u) (hwu : P.parent w=u) : v=w := by
    by_contra hNe
    have hU := (mem_filter.mp hu).2
    have hV := (mem_filter.mp hv).2.1
    have hW := (mem_filter.mp hw).2.1
    have hStep (x : S) (hx : x ≠ root) : P.depth (P.parent x)+1=P.depth x :=
      P.parent_depth x (by by_contra! h; exact hx (P.eq_root x (by omega)))
    have hVdepth := hStep v hV
    have hWdepth := hStep w hW
    have hUdepth := hStep u hU.1
    have hVne : v ≠ P.parent u := by
      intro he
      rw [hvu,he] at hVdepth
      omega
    have hWne : w ≠ P.parent u := by
      intro he
      rw [hwu,he] at hWdepth
      omega
    have hN : ({v,w,P.parent u} : Finset S) ⊆ U.neighborFinset u := by
      intro x hx
      rcases mem_insert.mp hx with he | hx
      · rw [he]
        have h := hAdj v hV
        rw [hvu] at h
        exact (U.mem_neighborFinset u v).mpr h.symm
      rcases mem_insert.mp hx with he | hx
      · rw [he]
        have h := hAdj w hW
        rw [hwu] at h
        exact (U.mem_neighborFinset u w).mpr h.symm
      · obtain rfl := mem_singleton.mp hx
        exact (U.mem_neighborFinset u _).mpr (hAdj u hU.1)
    have hCount := card_le_card hN
    rw [U.card_neighborFinset_eq_degree,hU.2.1,card_insert_of_notMem (by simp [hNe,hVne]),card_pair hWne] at hCount
    omega
  let boundary := good.filter fun v => P.parent v ∉ good
  have hBoundary : boundary.card ≤ 5*L.card+2 := by
    have hCover : boundary ⊆ bad.biUnion (fun v => U.neighborFinset v) := by
      intro v hv
      obtain ⟨hv,hno⟩ := mem_filter.mp hv
      exact mem_biUnion.mpr ⟨P.parent v,mem_compl.mpr hno,(U.mem_neighborFinset _ _).mpr (hAdj v (mem_filter.mp hv).2.1).symm⟩
    have hBd := (card_le_card hCover).trans card_biUnion_le
    simp_rw [U.card_neighborFinset_eq_degree] at hBd
    have hDeg := hDegSum bad
    change (∑ v ∈ bad, U.degree v)+2 ≤ 2*bad.card+leaf.card at hDeg
    omega
  obtain ⟨allEnds,hAd,hGood,hAll⟩ := P.pack_good_segments good 8 hRoot hChild
  change good.card ≤ (boundary.card+allEnds.card*9)*9 at hAll
  have hLarge : k ≤ allEnds.card := by change 81*k+50*(L.card+1) ≤ Fintype.card S at hRoom; omega
  obtain ⟨ends,hEnds,hCard⟩ := exists_subset_card_eq hLarge
  refine ⟨ends,hCard,⟨fun v hv => hAd.1 v (hEnds hv),fun v hv w hw h => hAd.2 v (hEnds hv) w (hEnds hw) h⟩,?_⟩
  intro v hv w hw
  have hw' := hGood v (hEnds hv) hw
  obtain ⟨hNe,hTwo,hL⟩ := (mem_filter.mp hw').2
  exact ⟨hTwo,(core_degree_eq_of_not_leaf_parent T hT w hL).symm.trans hTwo,hNe⟩

end

end HarmoniousTrees.CompactDense
