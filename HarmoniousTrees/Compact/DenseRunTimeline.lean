module

public import HarmoniousTrees.Compact.DenseRunReach

@[expose] public section

/-! The expanded domain includes the lower neighbour before it is needed by the next ordinary vertex. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {T : SimpleGraph V} [DecidableRel T.Adj] {r : V} {M n : ℕ}
  {L : TreeLayers T r M}

namespace CleanRuns

variable (P : CleanRuns L I) (H : HeldPair T)

variable (F : Front L (P.region H) P.marks false)

def schedule (i : ℕ) := P.expand (F.before i)

theorem start_apart (hM : 2 ≤ M) : Disjoint F.start P.marks := by
  apply disjoint_left.mpr
  intro x hx hm
  obtain ⟨i,_,rfl⟩ := mem_image.mp hm
  exact (mem_sdiff.mp (P.waiting_ends H hM F i).1).2 hx

theorem schedule_zero (hM : 2 ≤ M) : P.schedule H F 0 = F.start := by
  rw [schedule,F.before_zero,P.expand_clean (P.start_apart H F hM)]

theorem schedule_last : P.schedule H F (2*M) = P.expand (P.region H) := by
  rw [schedule,F.before_last]

theorem earlier_head (hM : 2 ≤ M) (i : I) :
    P.head i ∈ F.before (L.time P.marks (P.tail i)) :=
  mem_union_right _ (mem_filter.mpr ⟨(P.waiting_ends H hM F i).1,P.head_before_tail i⟩)

theorem timeline (hM : 2 ≤ M) (hr : r ∈ skeletonVertices T) : F.Timeline (P.schedule H F) := by
  constructor
  · intro v hv hh
    exact F.before_fresh v hv ((P.expand_restrict H (F.before_subset _) (mem_sdiff.mp hv).1).mp hh)
  · intro v hv u hp
    rcases P.parent_case H hr (mem_sdiff.mp hv).1 hp with hu|⟨i,rfl,rfl⟩
    · exact P.expand_self _ (F.before_parent _ hv _ hp hu)
    exact mem_biUnion.mpr ⟨_,P.earlier_head H F hM i,P.bundle_even _ _⟩
  · intro v hv w hw ha
    obtain ⟨x,hx,hw'⟩ := mem_biUnion.mp hw
    rcases P.bundle_cases hw' with rfl|⟨i,j,_,rfl⟩
    · exact F.before_earlier v hv _ hx
    obtain ⟨he,hj⟩ := P.extra_adj H i j (P.expand_self _ (mem_sdiff.mp hv).1) ha.symm
    have hj' : j=2 := Fin.ext hj
    subst j
    rw [he]
    exact (P.increasing i (by decide : (7:Fin 9)<8)).le
  · intro v hv u hp hHigh
    rcases P.parent_case H hr (mem_sdiff.mp hv).1 hp with hu|⟨i,rfl,rfl⟩
    · exact hu
    have hDeg : T.degree (P.even i 3)=2 := P.path_degree _ _
    omega

theorem extra_isolated (hM : 2 ≤ M) {i v x} (hv : v ∈ F.batch i)
    (hx : x ∈ P.bundle v) (hne : x ≠ v) {y} (hy : y ∈ P.schedule H F (i+1)) :
    ¬ T.Adj x y := by
  intro ha
  obtain ⟨k,j,rfl,rfl⟩ := (P.bundle_cases hx).resolve_left hne
  have hy' := P.expand_mono (F.before_subset _) hy
  obtain ⟨rfl,_⟩ := P.extra_adj H k j hy' ha
  have ht := (P.waiting_ends H hM F k).2
  have hh := (P.expand_restrict H (F.before_subset _) (P.tail_mem H k)).mp hy
  have hPrev := (mem_union.mp hh).resolve_left (mem_sdiff.mp ht).2
  have he := (mem_filter.mp hPrev).2
  have he' := (mem_filter.mp hv).2
  have := P.head_before_tail k
  omega

end CleanRuns

end

end HarmoniousTrees.CompactDense
