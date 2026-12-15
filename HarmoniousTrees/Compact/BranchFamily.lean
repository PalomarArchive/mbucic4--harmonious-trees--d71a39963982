module

public import HarmoniousTrees.Compact.RetainedBranch
public import HarmoniousTrees.Compact.PlaceCounts
public import HarmoniousTrees.Compact.OrdinaryBranches

@[expose] public section

/-! Turn each retained block of siblings into a disjoint bounded region
whose parent belongs to the labelled part of the tree. -/

namespace HarmoniousTrees.Compact

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} {g : V}

theorem SiblingBlocks.branch_family (hT : T.IsTree) (g : V)
    (retained fixed light : Finset V) (K : ℕ)
    (blocks : SiblingBlocks retained (ParentDepth.ofTree hT g).parent 8)
    (hg : g ∈ fixed) (hClosed : ∀ v ∈ fixed, 0 < (ParentDepth.ofTree hT g).depth v →
      (ParentDepth.ofTree hT g).parent v ∈ fixed)
    (hRet : ∀ v ∈ retained, v ∈ skeletonVertices T ∧ v ∉ fixed ∧
      (ParentDepth.ofTree hT g).parent v ∈ fixed ∧
      ((ParentDepth.ofTree hT g).descendantSet v).card ≤ K ∧
      (ParentDepth.ofTree hT g).descendantSet v ⊆ light)
    (hDis : (retained : Set V).PairwiseDisjoint (ParentDepth.ofTree hT g).descendantSet) :
    ∃ branch : blocks.blocks → RetainedBranch (ParentDepth.ofTree hT g),
      Pairwise (fun a b => Disjoint (branch a).hull (branch b).hull) ∧
      ∀ j, (branch j).site ∈ fixed ∧ (branch j).hull.card ≤ 8*K ∧ (branch j).hull ⊆ light \ fixed := by
  classical
  let P := ParentDepth.ofTree hT g
  have hBranch (j : blocks.blocks) : ∃ B : RetainedBranch P, B.roots = j.val ∧ B.site ∈ fixed := by
    have hCard := blocks.size_eq j.val j.property
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < j.val.card by omega)
    have hSub := blocks.subset j.val j.property
    obtain ⟨B,hRoot,hSite⟩ := exists_retained_branch (g := g) hT j.val (P.parent v)
      (fun w hw he => (hRet w (hSub hw)).2.1 (he.symm ▸ hg)) hCard
      (fun w hw => (hRet w (hSub hw)).1)
      (fun w hw => blocks.same_key _ j.property w hw v hv)
    exact ⟨B,hRoot,hSite.symm ▸ (hRet v (hSub hv)).2.2.1⟩
  choose branch hRoot hSite using hBranch
  have hSub (j : blocks.blocks) : (branch j).roots ⊆ retained := by
    rw [hRoot]
    exact blocks.subset _ j.property
  refine ⟨branch,?_,?_⟩
  · intro a b hab
    apply RetainedBranch.hull_disjoint
    · rw [hRoot,hRoot]
      exact blocks.disjoint a.property b.property (fun he => hab (Subtype.ext he))
    · have h : (branch a).roots ∪ (branch b).roots ⊆ retained := Finset.union_subset (hSub _) (hSub _)
      exact fun _ hu _ hv hne => hDis (h hu) (h hv) hne
  · intro j
    refine ⟨hSite j,(branch j).hull_card K ?_ (fun v hv => (hRet v (hSub j hv)).2.2.2.1),?_⟩
    · rw [hRoot,blocks.size_eq _ j.property]
    · intro w hw
      obtain ⟨v,hv,hw⟩ := Finset.mem_biUnion.mp hw
      have h := hRet v (hSub j hv)
      exact Finset.mem_sdiff.mpr ⟨h.2.2.2.2 hw,P.descendant_avoids_trunk hClosed h.2.1 hw⟩

end HarmoniousTrees.Compact
