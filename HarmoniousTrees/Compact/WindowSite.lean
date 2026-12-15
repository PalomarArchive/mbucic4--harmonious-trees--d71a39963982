module

public import HarmoniousTrees.Compact.WindowSchedule

@[expose] public section

/-! An internal position has a unique child in the trunk. A held
descendant either follows that child or stays in the same side forest. -/

namespace HarmoniousTrees.Compact

variable {V I J : Type*} [DecidableEq V] [Fintype V] {D : ParentDepth V}
  {trunk fixed : Finset V} {hg : D.root ∈ trunk} {R : PartialRows D.parent D.root}

structure WindowSite (D : ParentDepth V) {trunk : Finset V} (hg : D.root ∈ trunk)
    (path : PathPlace D.parent) : Prop where
  inside : path.windowSites ⊆ trunk
  child : ∀ j, j+1 < 25 → ∀ v, D.parent v = path.atPos j →
    v ∈ D.sideHull hg path.windowSites
  unique : ∀ j, j+1 < 25 → ∀ v ∈ trunk, D.parent v = path.atPos j → v = path.atPos (j+1)

namespace WindowSite

variable {m : MarkedPath D.parent} (X : WindowSite D hg m.path)

include X in
theorem ready (hClosed : ∀ v ∈ trunk, 0 < D.depth v → D.parent v ∈ trunk)
    (hUpper : m.upper ∈ R.used) (hLower : m.lower ∈ R.used)
    (hFresh : ∀ v ∈ m.inside, v ∉ R.used)
    (hDom : ∀ v ∈ R.used, v ∈ D.sideHull hg m.path.windowSites → v ∈ trunk) :
    LocalWindow D R m (D.sideHull hg m.path.windowSites) := by
  have hb := m.slice.bound
  refine ⟨hUpper,hLower,hFresh,?_,?_⟩
  · intro j hj hk v hp hu
    have he := X.unique j (by omega) v (hDom v hu (X.child j (by omega) v hp)) hp
    refine ⟨he,?_⟩
    by_contra hn
    exact hFresh v (m.inside_iff.mpr ⟨j+1,by omega,by omega,he.symm⟩) hu
  · have hs : m.inside ⊆ D.sideHull hg m.inside := by
      intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        rw [D.anchor_fixed hg (X.inside (m.span_subset (m.inside_subset hv)))]
        exact hv⟩
    have hStop (v) (hv : v ∈ trunk) (hp : D.parent v ∈ m.inside) (hn : v ∉ m.inside) :
        v ∈ R.used.toFinset := by
      obtain ⟨j,hj,hk,he⟩ := m.inside_iff.mp hp
      have eq := X.unique j (by omega) v hv he.symm
      have h : j+1 = m.slice.last := by
        by_contra hh
        exact hn (m.inside_iff.mpr ⟨j+1,by omega,by omega,eq.symm⟩)
      rw [eq,h]
      exact List.mem_toFinset.mpr hLower
    intro v hv
    have h : v ∈ D.sideHull hg m.inside :=
      D.held_inside_sideHull hg hClosed hs hStop (ParentDepth.mem_heldSet.mp hv)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,m.span_subset
      (m.inside_subset (Finset.mem_filter.mp h).2)⟩

end WindowSite

namespace TrunkPartition

variable {m : I → MarkedPath D.parent} {gap : J → TrunkGap D.parent}
  (T : TrunkPartition D fixed trunk m gap)

include T in
theorem local_of_cover (hg : D.root ∈ trunk) (hClosed : ∀ v ∈ trunk, 0 < D.depth v → D.parent v ∈ trunk)
    (hold : Finset I)
    (hCover : ∀ v ∈ trunk, v ∈ R.used ∨ ∃ a ∈ hold, v ∈ (m a).inside)
    (hFresh : ∀ a ∈ hold, ∀ v ∈ (m a).inside, v ∉ R.used)
    (i : I) (hi : i ∈ hold) (site : WindowSite D hg (m i).path)
    (hDom : ∀ v ∈ R.used, v ∈ D.sideHull hg (m i).path.windowSites → v ∈ trunk) :
    LocalWindow D R (m i) (D.sideHull hg (m i).path.windowSites) := by
  have he (v) (hv : v ∈ (m i).endpoints) : v ∈ R.used := by
    have hm : v ∈ (m i).span := Finset.mem_union_left _ hv
    rcases hCover _ (T.spanTrunk i hm) with h|⟨j,_,hj⟩
    · exact h
    by_cases hij : i = j
    · subst j
      exact (Finset.disjoint_left.mp (m i).inside_away hj hv).elim
    exact (Finset.disjoint_left.mp (MarkedPath.cross T.windows hij) hm ((m j).inside_subset hj)).elim
  exact site.ready hClosed (he _ (by simp [MarkedPath.endpoints]))
    (he _ (by simp [MarkedPath.endpoints])) (hFresh i hi) hDom

end TrunkPartition
end HarmoniousTrees.Compact
