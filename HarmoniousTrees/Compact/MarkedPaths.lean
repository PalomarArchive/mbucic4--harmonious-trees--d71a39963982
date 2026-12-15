module

public import HarmoniousTrees.Compact.RunLift

@[expose] public section

/-! A marked subpath has two assigned boundary vertices. Its internal
vertices are left for repair, closing, or the last saved place. -/

namespace HarmoniousTrees.Compact

variable {V I J : Type*} [DecidableEq V] {parent : V → V}

structure MarkedPath (parent : V → V) where
  path : PathPlace parent
  slice : PathSlice

namespace MarkedPath

variable (s : MarkedPath parent)

def upper := s.path.atPos s.slice.first
def lower := s.path.atPos s.slice.last
def inside := (Finset.Ioo s.slice.first s.slice.last).image s.path.atPos
def endpoints : Finset V := {s.upper,s.lower}
def span := s.endpoints ∪ s.inside

theorem inside_iff {v : V} : v ∈ s.inside ↔
    ∃ j, s.slice.first < j ∧ j < s.slice.last ∧ s.path.atPos j = v := by
  simp [inside,and_assoc]

theorem upper_ne_lower : s.upper ≠ s.lower :=
  s.path.atPos_ne (by have := s.slice.lt; have := s.slice.bound; omega)
    (by have := s.slice.bound; omega) s.slice.lt.ne

theorem inside_away : Disjoint s.inside s.endpoints := by
  apply Finset.disjoint_left.mpr
  intro v hv he
  obtain ⟨j,hj,hj',rfl⟩ := s.inside_iff.mp hv
  have hb := s.slice.bound
  rcases Finset.mem_insert.mp he with he|he
  · exact s.path.atPos_ne (by omega) (by omega) hj.ne' he
  · exact s.path.atPos_ne (by omega) (by omega) hj'.ne (Finset.mem_singleton.mp he)

theorem span_subset : s.span ⊆ s.path.windowSites := by
  intro v hv
  rcases Finset.mem_union.mp hv with h|h
  · rcases Finset.mem_insert.mp h with rfl|h
    · exact s.path.atPos_mem _
    · exact (Finset.mem_singleton.mp h).symm ▸ s.path.atPos_mem _
  · obtain ⟨j,_,_,rfl⟩ := s.inside_iff.mp h
    exact s.path.atPos_mem _

theorem upper_mem : s.upper ∈ s.span := Finset.mem_union_left _ (Finset.mem_insert_self _ _)

theorem lower_mem : s.lower ∈ s.span := Finset.mem_union_left _ (by simp [endpoints])

theorem inside_subset : s.inside ⊆ s.span := Finset.subset_union_right

end MarkedPath

structure TrunkPartition (D : ParentDepth V) (fixed trunk : Finset V)
    (mark : I → MarkedPath D.parent) (gap : J → TrunkGap D.parent) : Prop where
  windows : Pairwise (fun a b => Disjoint (mark a).path.windowSites (mark b).path.windowSites)
  spanFixed : ∀ i, Disjoint (mark i).span fixed
  spanTrunk : ∀ i, (mark i).span ⊆ trunk
  gapDisjoint : Pairwise (fun a b => Disjoint (gap a).middle.toFinset (gap b).middle.toFinset)
  unique : Function.Injective (fun a => (gap a).bottom)
  top : ∀ j, (gap j).top ∈ fixed ∨ ∃ i, (mark i).lower = (gap j).top
  bottom : ∀ v, (∃ j, (gap j).bottom = v) ↔
    (v ∈ fixed ∧ v ≠ D.root ∧ D.parent v ∉ fixed) ∨ ∃ i, (mark i).upper = v
  middle : ∀ j v, v ∈ (gap j).middle → v ∈ trunk ∧ v ∉ fixed ∧ ∀ i, v ∉ (mark i).span
  cover : ∀ v ∈ trunk, v ∈ fixed ∨ (∃ i, v ∈ (mark i).span) ∨ ∃ j, v ∈ (gap j).middle

namespace ParentDepth

variable [Fintype V] (P : ParentDepth V) {core : Set V} [Fintype core] (hRoot : P.root ∈ core)
  (hClosed : ∀ v ∈ core, P.parent v ∈ core)
  {D H : Finset core} (A : RunAtlas (P.restrict core hRoot hClosed) D H)

noncomputable def atlasMark (s : A.selected) : MarkedPath P.parent :=
  ⟨P.atlasPath hRoot hClosed A s,A.slice s.val⟩

theorem atlasMark_span (s : A.selected) :
    (P.atlasMark hRoot hClosed A s).span = (A.marked s.val).image Subtype.val := by
  have he : (P.atlasMark hRoot hClosed A s).inside = (A.inside s.val).image Subtype.val := by
    ext x
    rw [MarkedPath.inside_iff,P.atlas_inside_iff]
    rfl
  rw [MarkedPath.span,he,RunAtlas.marked,Finset.image_insert,Finset.image_insert,
    P.atlas_upper,P.atlas_lower]
  simp [MarkedPath.endpoints,MarkedPath.upper,MarkedPath.lower,atlasMark]

end ParentDepth
end HarmoniousTrees.Compact
