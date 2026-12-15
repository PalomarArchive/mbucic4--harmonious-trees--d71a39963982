module

public import HarmoniousTrees.Compact.DenseLeafDispatch
public import HarmoniousTrees.Compact.DenseLeafMarks
public import HarmoniousTrees.Compact.MissingVertex

@[expose] public section

/-! Realise a prescribed set of leaf parents, keeping the held vertex for the final correction. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  [Fintype (skeletonVertices T)] {m : ℕ}

set_option maxHeartbeats 900000 in
theorem choose_leaf_frame (hTree : T.IsTree) (r v : skeletonVertices T)
    (hDegree : (T.induce (skeletonVertices T)).degree v ≤ 2)
    (marks : Finset (skeletonVertices T)) (hSub : marks ⊆ denseLeafParents T) (hSize : marks.card = m)
    (hv : v ∉ marks) (hr : r ∉ marks) (hne : r ≠ v) :
    ∃ G : LeafFrame T r.val v.val m, G.marks = marks.image Subtype.val := by
  obtain ⟨pending,leaf,parent,hCount,hInj,hPend,hMap⟩ := choose_distinct_pending_leaves T marks hSub
  let leaves := directLeavesFinset T v.val
  let region := pendingᶜ \ insert v.val leaves
  have hHeld (w) (hw : w ∈ leaves) : IsLeafAt T w v.val := mem_directLeavesFinset.mp hw
  have hParent (w : pending) : (parent w).val = (leaf.symm w).val.val := by
    simpa using hMap (leaf.symm w)
  have hFree (x : skeletonVertices T) : x.val ∈ (pendingᶜ : Finset V) :=
    mem_compl.mpr (fun h => leaf_outside_skeleton (hPend ⟨x.val,h⟩) x.property)
  have hAvailable (x : skeletonVertices T) (hx : x ≠ v) : x.val ∈ region := by
    refine mem_sdiff.mpr ⟨hFree x,fun h => ?_⟩
    rcases mem_insert.mp h with h|h
    · exact hx (Subtype.ext h)
    · exact leaf_outside_skeleton (hHeld _ h) x.property
  have hApart : leaves ⊆ (pendingᶜ : Finset V) := by
    intro x hx
    apply mem_compl.mpr
    intro h
    let w : pending := ⟨x,h⟩
    have he := (hPend w).2 v.val (hHeld x hx).1
    rw [hParent] at he
    exact hv ((show v = (leaf.symm w).val from Subtype.ext he).symm ▸ (leaf.symm w).property)
  have hearlier : (region ∩ T.neighborFinset v.val).card ≤ 2 := by
    let U := T.induce (skeletonVertices T)
    have hIncl : region ∩ T.neighborFinset v.val ⊆ (U.neighborFinset v).image Subtype.val := by
      intro x hx
      obtain ⟨hReg,hAdj⟩ := mem_inter.mp hx
      have ha := (T.mem_neighborFinset _ _).mp hAdj
      have hc : x ∈ skeletonVertices T := by
        by_contra hn
        have hh : (T.neighborSet x).Subsingleton := Classical.byContradiction hn
        apply (mem_sdiff.mp hReg).2
        exact mem_insert_of_mem (mem_directLeavesFinset.mpr ⟨ha.symm,fun y hy => hh hy ha.symm⟩)
      exact mem_image.mpr ⟨⟨x,hc⟩,(U.mem_neighborFinset _ _).mpr ha,rfl⟩
    refine (card_le_card hIncl).trans (card_image_le.trans ?_)
    rw [U.card_neighborFinset_eq_degree]
    exact hDegree
  have hFrame : ∃ G : LeafFrame T r.val v.val m, G.marks = denseLeafMarks pending parent := by
    refine ⟨⟨pending,parent,hInj,hPend,hCount.trans hSize,leaves,region,hAvailable _ hne,
      fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _),hHeld,?_,?_,hearlier,?_,?_,?_,?_⟩,rfl⟩
    · apply disjoint_left.mpr
      intro x hx h
      rcases mem_insert.mp h with h|h
      · exact (hHeld x hx).1.ne h
      · exact (mem_sdiff.mp h).2 (mem_insert_of_mem hx)
    · apply Subset.antisymm
      · exact union_subset hApart (insert_subset (hFree v) sdiff_subset)
      intro x hx
      by_cases h : x ∈ insert v.val leaves
      · rcases mem_insert.mp h with h|h
        · exact mem_union_right _ (mem_insert.mpr (.inl h))
        · exact mem_union_left _ h
      exact mem_union_right _ (mem_insert_of_mem (mem_sdiff.mpr ⟨hx,h⟩))
    · by_contra! h
      apply v.property
      rw [← Set.ncard_le_one_iff_subsingleton,T.ncard_neighborSet]
      omega
    · rw [← T.card_neighborFinset_eq_degree]
      exact card_le_card (fun x hx => (T.mem_neighborFinset _ _).mpr (hHeld x hx).1.symm)
    · intro w
      rw [hParent]
      exact ⟨hAvailable _ (fun e => hv (e ▸ (leaf.symm w).property)),
        fun e => hr ((show (leaf.symm w).val = r from Subtype.ext e) ▸ (leaf.symm w).property)⟩
    · intro M L hCore x _ hx u hu
      have hu' := L.parent_not_leaf r.property hu
      refine hAvailable ⟨u,hu'⟩ ?_
      intro he
      have he' : u = v.val := congrArg Subtype.val he
      exact hx (hCore ((T.mem_neighborFinset _ _).mpr (he' ▸ (L.adjacent _ _ hu).symm)))
  obtain ⟨G,hG⟩ := hFrame
  refine ⟨G, hG.trans ?_⟩
  ext x
  constructor
  · intro h
    obtain ⟨w,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨_,(leaf.symm w).property,(hParent w).symm⟩
  · intro h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨leaf ⟨w,hw⟩,mem_univ _,hMap ⟨w,hw⟩⟩

end

end HarmoniousTrees.CompactDense
