module

public import HarmoniousTrees.Compact.DenseStarRealise

@[expose] public section

/-! Two families of first-level vertices. The ordinary stars avoid the marks. The optional common family has a single parent labelled zero. -/

open Finset Filter
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

noncomputable section

namespace TreeLayers

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {r : V} {M : ℕ} (L : TreeLayers T r M) (region marks : Finset V)

def small := region ∩ L.core

def centres (_L : TreeLayers T r M) (region : Finset V) := insert r (highDegree T M ∩ region)

def stars := region.filter fun v => v ∉ L.core ∧ v ∉ marks ∧ v ∉ L.exceptional ∧
  ∃ a ∈ highDegree T M ∩ region, L.parent v = some a

def common := marks.filter fun v => v ∈ region ∧ v ∉ L.core ∧ v ∉ L.exceptional

theorem small_mem (hr : r ∈ region) : r ∈ L.small region := mem_inter.mpr ⟨hr,L.root_mem⟩

theorem centres_sub (hr : r ∈ region) : L.centres region ⊆ L.small region := by
  intro v hv
  rcases mem_insert.mp hv with h|h
  · subst v
    exact L.small_mem region hr
  obtain ⟨ha,hb⟩ := mem_inter.mp h
  exact mem_inter.mpr ⟨hb,L.marked ha⟩

theorem centres_card : (L.centres region).card ≤ (highDegree T M).card + 1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (card_le_card inter_subset_left) _)

theorem stars_sub : L.stars region marks ⊆ region := filter_subset _ _

theorem stars_outside : Disjoint (L.stars region marks) L.core :=
  disjoint_left.mpr fun _ h => (mem_filter.mp h).2.1

theorem stars_unmarked : Disjoint (L.stars region marks) marks :=
  disjoint_left.mpr fun _ h => (mem_filter.mp h).2.2.1

theorem stars_room [Fintype (skeletonVertices T)] :
    (L.stars region marks).card + Fintype.card (skeletonVertices T) ≤
      Fintype.card V + 2*(highDegree T M).card := by
  apply L.room
  intro v hv
  obtain ⟨a,ha,he⟩ := (mem_filter.mp hv).2.2.2.2
  exact ⟨a,(mem_inter.mp ha).1,he⟩

theorem stars_level {v} (hv : v ∈ L.stars region marks) : L.level v = 1 := by
  obtain ⟨_,hc,_,_,u,hu,hp⟩ := mem_filter.mp hv
  rw [L.succ v u hc hp,(L.zero _).mpr (L.marked (mem_inter.mp hu).1)]

theorem field (hr : r ∈ region) :
    Nonempty (StarField T (L.small region) (L.stars region marks) (L.centres region)) := by
  have hOwner (v : V) : ∃ a : L.centres region, v ∈ L.stars region marks → L.parent v = some a.val := by
    by_cases h : v ∈ L.stars region marks
    · obtain ⟨a,ha,he⟩ := (mem_filter.mp h).2.2.2.2
      exact ⟨⟨a,mem_insert_of_mem ha⟩,fun _ => he⟩
    · exact ⟨⟨r,mem_insert_self _ _⟩,fun hv => (h hv).elim⟩
  choose g hg using hOwner
  refine ⟨⟨L.centres_sub region hr,g,Disjoint.mono_right inter_subset_right (L.stars_outside region marks),
    fun v hv => L.adjacent _ _ (hg v hv),?_⟩⟩
  intro v hv w hw hAdj
  obtain ⟨_,hc,_,he,_⟩ := mem_filter.mp hv
  apply L.single_earlier hc (hg v hv) he _ hAdj
  rw [L.stars_level region marks hv]
  rcases mem_union.mp hw with h|h
  · exact ((L.zero _).mpr (mem_inter.mp h).2).le.trans (Nat.zero_le _)
  · exact (L.stars_level region marks h).le

theorem common_count (hm : marks ⊆ region) :
    marks.card ≤ (L.common region marks).card + 2*L.core.card := by
  have hs : marks ⊆ L.common region marks ∪ (L.core ∪ L.exceptional) := by
    intro v hv
    by_cases h : v ∈ L.core
    · exact mem_union_right _ (mem_union_left _ h)
    by_cases he : v ∈ L.exceptional
    · exact mem_union_right _ (mem_union_right _ he)
    exact mem_union_left _ (mem_filter.mpr ⟨hv,hm hv,h,he⟩)
  have := (card_le_card hs).trans (card_union_le _ _)
  have := card_union_le L.core L.exceptional
  have := L.exceptional_card
  omega

theorem common_parent (ha : ∀ v ∈ marks, T.Adj r v) {v} (hv : v ∈ L.common region marks) :
    L.parent v = some r ∧ L.level v = 1 := by
  have hp := (L.edges _ _ (ha v (mem_filter.mp hv).1)).resolve_left (by rw [L.root]; simp)
  exact ⟨hp,by rw [L.succ v r (mem_filter.mp hv).2.2.1 hp,(L.zero _).mpr L.root_mem]⟩

theorem common_field (hr : r ∈ region) (ha : ∀ v ∈ marks, T.Adj r v)
    (U : Finset V) (hu : U ⊆ L.stars region marks) :
    Nonempty (StarField T (L.small region ∪ U) (L.common region marks) {r}) := by
  refine ⟨⟨singleton_subset_iff.mpr (mem_union_left _ (L.small_mem region hr)),
    fun _ => ⟨r,mem_singleton_self _⟩,?_,fun v hv => (ha _ (mem_filter.mp hv).1).symm,?_⟩⟩
  · apply disjoint_left.mpr
    intro v hv he
    obtain ⟨h,_,hc,_⟩ := mem_filter.mp hv
    rcases mem_union.mp he with h'|h'
    · exact hc (mem_inter.mp h').2
    · exact disjoint_left.mp (L.stars_unmarked region marks) (hu h') h
  · intro v hv w hw he
    obtain ⟨hp,hv'⟩ := L.common_parent region marks ha hv
    obtain ⟨_,_,hc,hn⟩ := mem_filter.mp hv
    apply L.single_earlier hc hp hn _ he
    rw [hv']
    rcases mem_union.mp hw with h|h
    · rcases mem_union.mp h with h|h
      · exact ((L.zero _).mpr (mem_inter.mp h).2).le.trans (Nat.zero_le _)
      · exact (L.stars_level region marks (hu h)).le
    · exact (L.common_parent region marks ha h).2.le

end TreeLayers

end

end HarmoniousTrees.CompactDense
