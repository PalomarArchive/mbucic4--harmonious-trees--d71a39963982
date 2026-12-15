module

public import HarmoniousTrees.Compact.DenseRunTimeline
public import HarmoniousTrees.Compact.DenseRunOffsets

@[expose] public section

/-! Turn the directed intervals into actual path batches and read their four assigned values. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

open PathDraw

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {T : SimpleGraph V} [DecidableRel T.Adj] {r : V} {M n : ℕ}
  {L : TreeLayers T r M}

namespace CleanRuns

variable (P : CleanRuns L I) (H : HeldPair T)

variable (F : Front L (P.region H) P.marks false)

theorem batch_region {i} {v} (hv : v ∈ F.batch i) : v ∈ P.region H :=
  (mem_sdiff.mp (mem_filter.mp hv).1).1

theorem batch_mark {i} (hi : i < 2*M) {v} (hv : v ∈ F.batch i) :
    slot (markTag (M := M)) i = true ↔ v ∈ P.marks := by
  rw [slot,dite_eq_left hi]
  exact F.batch_tag (i := ⟨i,hi⟩) hv

theorem schedule_next (i) :
    P.schedule H F (i+1) = P.schedule H F i ∪ (F.batch i).biUnion P.bundle := by
  rw [schedule,F.before_next,expand,union_biUnion,union_comm]
  rfl

theorem bundle_fresh {i} {v} (hv : v ∈ F.batch i) :
    Disjoint (P.bundle v) (P.schedule H F i) := by
  apply disjoint_left.mpr
  intro x hx hw
  obtain ⟨u,hu,hx'⟩ := mem_biUnion.mp hw
  have hne : v ≠ u := by
    rintro rfl
    have hh := F.before_fresh v (mem_filter.mp hv).1
    rw [(mem_filter.mp hv).2] at hh
    exact hh hu
  exact disjoint_left.mp (P.separate H (P.batch_region H F hv) (F.before_subset _ hu) hne) hx hx'

theorem bundle_edges (hM : 2 ≤ M) {i v x y} (hv : v ∈ F.batch i) (hx : x ∈ P.bundle v)
    (hy : y ∈ P.schedule H F (i+1)) (ha : T.Adj x y) : x = v ∧ y ∈ P.schedule H F i := by
  have he : x = v := Classical.byContradiction fun h => P.extra_isolated H F hM hv hx h hy ha
  refine ⟨he,?_⟩
  subst x
  have hNew : v ∈ P.schedule H F (i+1) := by
    rw [P.schedule_next]
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,hv,P.bundle_self _⟩)
  rw [P.schedule_next] at hy
  apply (mem_union.mp hy).resolve_right
  intro hh
  obtain ⟨u,hu,hy⟩ := mem_biUnion.mp hh
  have he' : y = u := Classical.byContradiction fun h => P.extra_isolated H F hM hu hy h hNew ha.symm
  subst y
  obtain ⟨hw,ht⟩ := mem_filter.mp hv
  obtain ⟨hw',ht'⟩ := mem_filter.mp hu
  exact L.levels_distinct (F.waiting_outside hw) (F.waiting_outside hw')
    (L.time_same P.marks (ht.trans ht'.symm)) ha

variable [NeZero n]

def make_batch (hn : 6 < n) (hM : 2 ≤ M) (i) (hi : i < 2*M) :
    PathBatch T (P.schedule H F i) (F.batch i) (P.schedule H F (i+1))
      (slot (markTag (M := M)) i) n where
  group := P.bundle
  offset := P.offset n
  member := fun v _ => P.bundle_self v
  origin := fun _ hv => P.offset_rep H (P.batch_region H F hv)
  steps := fun _ hv => P.bundle_steps H (P.batch_region H F hv) (P.batch_mark H F hi hv)
  injective := fun v _ => P.bundle_offset_inj hn v
  fresh := fun _ hv => P.bundle_fresh H F hv
  separate := fun _ hv _ hu => P.separate H (P.batch_region H F hv) (P.batch_region H F hu)
  cover := P.schedule_next H F i
  edges := fun _ hv _ hx _ hy => P.bundle_edges H F hM hv hx hy

theorem assigned (hn : 6 < n) (hM : 2 ≤ M) (g : V → ZMod n) (d : ZMod n → PathCoin)
    (hRun : ∀ i (hi : i < 2*M), (P.make_batch H F hn hM i hi).aligned (F.batch i) g ∧
      (slot (markTag (M := M)) i = true → ∀ v ∈ F.batch i, g v ∈ starts d ∪ Y d)) (k : I) :
    (∀ j, g (P.even k j) = g (P.head k) + j.val • (2:ZMod n)) ∧
      g (P.head k) ∈ starts d ∪ Y d := by
  let i := L.time P.marks (P.head k)
  have hi : i < 2*M := L.time_lt _ _
  have hv : P.head k ∈ F.batch i := mem_filter.mpr ⟨(P.waiting_ends H hM F k).1,rfl⟩
  obtain ⟨ha,hh⟩ := hRun i hi
  refine ⟨fun j => ?_,hh ((P.batch_mark H F hi hv).mpr (P.mem_marks k)) _ hv⟩
  exact (ha _ hv _ (P.bundle_even k j)).trans (congrArg (g (P.head k) + ·) (P.offset_even k j))

end CleanRuns

end

end HarmoniousTrees.CompactDense
