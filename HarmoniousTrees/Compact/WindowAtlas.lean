module

public import HarmoniousTrees.Compact.AtlasPartition
public import HarmoniousTrees.Compact.WindowSite

@[expose] public section

/-! Index the run atlas by the chosen marking plan. Intervals omitted
from the plan become part of the intervening gaps. -/

namespace HarmoniousTrees.Compact

variable {V I J U : Type*} [DecidableEq V] {D : ParentDepth V}
  {fixed trunk : Finset V} {m : I → MarkedPath D.parent} {gap : J → TrunkGap D.parent}

theorem TrunkPartition.relabel (T : TrunkPartition D fixed trunk m gap)
    (f : U → I) (hf : Function.Bijective f) (p : U → MarkedPath D.parent)
    (he : ∀ i, m (f i) = p i) : TrunkPartition D fixed trunk p gap := by
  have hp : p = m ∘ f := funext (fun i => (he i).symm)
  subst p
  refine ⟨fun {_ _} h => T.windows (hf.1.ne h),fun i => T.spanFixed _,fun i => T.spanTrunk _,
    T.gapDisjoint,T.unique,?_,?_,?_,?_⟩
  · intro j
    rcases T.top j with h|⟨i,hi⟩
    · exact .inl h
    obtain ⟨u,rfl⟩ := hf.2 i
    exact .inr ⟨u,hi⟩
  · intro v
    rw [T.bottom]
    apply or_congr_right
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨u,rfl⟩ := hf.2 i
      exact ⟨u,hi⟩
    · rintro ⟨u,hu⟩
      exact ⟨f u,hu⟩
  · intro j v hv
    obtain ⟨a,b,c⟩ := T.middle j v hv
    exact ⟨a,b,fun i => c _⟩
  · intro v hv
    rcases T.cover v hv with h|⟨i,hi⟩|h
    · exact .inl h
    · obtain ⟨u,rfl⟩ := hf.2 i
      exact .inr (.inl ⟨u,hi⟩)
    · exact .inr (.inr h)

namespace ParentDepth

variable {W : Type} [DecidableEq W] [Fintype W] (P : ParentDepth W)
  {core : Set W} [Fintype core] (hRoot : P.root ∈ core)
  (hClosed : ∀ v ∈ core, P.parent v ∈ core) {main H : Finset core}
  (hs : (P.restrict core hRoot hClosed).root ∈ (P.restrict core hRoot hClosed).splitVertices main H)
  (hD : ∀ v ∈ main, 0 < (P.restrict core hRoot hClosed).depth v →
    (P.restrict core hRoot hClosed).parent v ∈ main)

include hD in
set_option maxHeartbeats 800000 in
theorem partition_plan [Fintype I] (hH : H ⊆ main) {sites : Finset (core × ℕ)}
    (hSub : sites ⊆ (P.restrict core hRoot hClosed).pathPlaces hs)
    (e : I ↪ sites) (cut : I → PathSlice) :
    ∃ (G : Type) (_ : Fintype G) (gap : G → TrunkGap P.parent),
      TrunkPartition P (((P.restrict core hRoot hClosed).fixedShort hs).image Subtype.val)
        (main.image Subtype.val)
        (fun i => ⟨P.fullPathPlace hRoot hClosed hs (hSub (e i).property),cut i⟩) gap := by
  classical
  let Q := P.restrict core hRoot hClosed
  let f := fun i => (e i).val
  have hInj : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  let slice := fun u => if h : ∃ i, f i = u then cut h.choose else PathSlice.long
  have hSlice (i) : slice (f i) = cut i := by
    have h : ∃ j, f j = f i := ⟨i,rfl⟩
    dsimp only [slice]
    rw [dif_pos h,hInj h.choose_spec]
  let A : Q.RunAtlas main H := ⟨hs,hD,Finset.univ.image f,by
    intro u hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    exact hSub (e i).property,slice⟩
  let g : I → A.selected := fun i => ⟨f i,Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
  have hb : Function.Bijective g := by
    refine ⟨fun i j h => hInj (congrArg (fun t : A.selected => t.val) h),?_⟩
    intro a
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp a.property
    exact ⟨i,Subtype.ext hi⟩
  refine ⟨A.GapIndex,inferInstance,P.originalGap hRoot hClosed A,
    (P.atlas_partition hRoot hClosed A hH).relabel g hb _ ?_⟩
  intro i
  rw [← hSlice i]
  rfl

include hD in
theorem plan_site (hD₀ : (P.restrict core hRoot hClosed).root ∈ main)
    (hRootPar : P.parent P.root = P.root) {s : core × ℕ}
    (h : s ∈ (P.restrict core hRoot hClosed).pathPlaces hs) :
    WindowSite P (trunk := main.image Subtype.val) (Finset.mem_image_of_mem Subtype.val hD₀)
      (P.fullPathPlace hRoot hClosed hs h) := by
  refine ⟨?_,?_,?_⟩
  · rw [P.windowSites_eq_fullWindow]
    exact P.fullWindow_subset_trunk hRoot hClosed hs hD h
  · intro j hj v hv
    rw [P.windowSites_eq_fullWindow]
    exact P.fullPath_children_in_hull hRoot hClosed hs hD₀ hD h hj hRootPar hv
  · intro j hj v hv hp
    exact P.fullPath_unique_trunk_child hRoot hClosed hs hD h hj hv (by
      rintro rfl
      rw [hRootPar] at hp
      exact P.fullPath_ne_root hRoot hClosed hs h j hp.symm) hp

end ParentDepth
end HarmoniousTrees.Compact
