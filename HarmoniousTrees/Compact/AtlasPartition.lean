module

public import HarmoniousTrees.Compact.MarkedPaths

@[expose] public section

/-! The concrete skeleton windows, lifted to the original tree, give
the marked path and gap partition used in the row construction. -/

namespace HarmoniousTrees.Compact.ParentDepth

variable {V : Type*} [Fintype V] [DecidableEq V] (P : ParentDepth V)
  {core : Set V} [Fintype core] (hRoot : P.root ∈ core)
  (hClosed : ∀ v ∈ core, P.parent v ∈ core)
  {D H : Finset core} (A : RunAtlas (P.restrict core hRoot hClosed) D H)

private theorem val_mem_image {s : Finset core} {v : core} :
    v.val ∈ s.image Subtype.val ↔ v ∈ s :=
  by
    constructor
    · intro h
      obtain ⟨w,hw,he⟩ := Finset.mem_image.mp h
      exact (Subtype.ext he : w = v) ▸ hw
    · exact Finset.mem_image_of_mem _

set_option maxHeartbeats 900000 in
theorem atlas_partition (hH : H ⊆ D) :
    TrunkPartition P (((P.restrict core hRoot hClosed).fixedShort A.split).image Subtype.val)
      (D.image Subtype.val) (P.atlasMark hRoot hClosed A) (P.originalGap hRoot hClosed A) := by
  let Q := P.restrict core hRoot hClosed
  let mark := P.atlasMark hRoot hClosed A
  have hUpper (s : A.selected) : (A.upper s.val).val = (mark s).upper :=
    P.atlas_upper hRoot hClosed A s
  have hLower (s : A.selected) : (A.lower s.val).val = (mark s).lower :=
    P.atlas_lower hRoot hClosed A s
  have hWindow (s : A.selected) : (mark s).path.windowSites = P.fullWindow hRoot hClosed s.val :=
    P.windowSites_eq_fullWindow hRoot hClosed A.split (A.valid s.property)
  refine ⟨?_,?_,?_,P.originalGap_disjoint hRoot hClosed A,P.originalGap_inj hRoot hClosed A,
    ?_,?_,?_,?_⟩
  · intro s t h
    change Disjoint (mark s).path.windowSites (mark t).path.windowSites
    rw [hWindow,hWindow]
    exact P.fullWindow_pairwise hRoot hClosed A.split A.closed
      (A.valid s.property) (A.valid t.property) (fun he => h (Subtype.ext he))
  · intro s
    rw [P.atlasMark_span]
    apply Finset.disjoint_left.mpr
    intro v hv hf
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.disjoint_left.mp (Q.fixedShort_disjoint_places A.split A.closed (A.valid s.property))
      (val_mem_image.mp hf) (A.marked_subset _ hx)
  · intro s
    apply (mark s).span_subset.trans
    rw [hWindow]
    exact P.fullWindow_subset_trunk hRoot hClosed A.split A.closed (A.valid s.property)
  · intro j
    rcases A.gap_top j with h|⟨s,hs,he⟩
    · exact .inl (Finset.mem_image_of_mem Subtype.val h)
    · exact .inr ⟨⟨s,hs⟩,(hLower ⟨s,hs⟩).symm.trans (congrArg Subtype.val he)⟩
  · intro v
    have hB (x : core) : (∃ j, (P.originalGap hRoot hClosed A j).bottom = x.val) ↔
        x ∈ A.longEnds ∨ ∃ s ∈ A.selected, A.upper s = x := by
      rw [← A.gap_bottom_iff x]
      exact exists_congr (fun _ => Subtype.val_injective.eq_iff)
    constructor
    · rintro ⟨j,rfl⟩
      let x := (A.gap j).bottom
      rcases (hB x).mp ⟨j,rfl⟩ with h|⟨s,hs,he⟩
      · obtain ⟨hf,hn,hp⟩ := (A.fixed_boundary hH _).mp h
        refine .inl ⟨Finset.mem_image_of_mem Subtype.val hf,fun he => hn (Subtype.ext he),?_⟩
        exact fun he => hp ((val_mem_image (v := Q.parent x)).mp he)
      · exact .inr ⟨⟨s,hs⟩,(hUpper ⟨s,hs⟩).symm.trans (congrArg Subtype.val he)⟩
    · rintro (⟨hf,hn,hp⟩|⟨s,rfl⟩)
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hf
        exact (hB x).mpr (.inl ((A.fixed_boundary hH _).mpr
          ⟨hx,fun he => hn (congrArg Subtype.val he),fun h => hp (Finset.mem_image_of_mem Subtype.val h)⟩))
      · change ∃ j, (P.originalGap hRoot hClosed A j).bottom = (mark s).upper
        rw [← hUpper]
        exact (hB _).mpr (.inr ⟨s.val,s.property,rfl⟩)
  · intro j v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    obtain ⟨hD,hf,hm⟩ := A.gap_inside j hx
    refine ⟨Finset.mem_image_of_mem Subtype.val hD,fun h => hf (val_mem_image.mp h),?_⟩
    intro s
    rw [P.atlasMark_span]
    exact fun h => hm _ s.property (val_mem_image.mp h)
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    rcases A.covers hx with h|⟨s,hs,h⟩|⟨j,h⟩
    · exact .inl (Finset.mem_image_of_mem Subtype.val h)
    · refine Or.inr (Or.inl ⟨⟨s,hs⟩,?_⟩)
      rw [P.atlasMark_span]
      exact Finset.mem_image_of_mem Subtype.val h
    · exact Or.inr (Or.inr ⟨j,List.mem_map_of_mem h⟩)

end HarmoniousTrees.Compact.ParentDepth
