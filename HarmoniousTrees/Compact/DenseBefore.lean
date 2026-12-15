module

public import HarmoniousTrees.Compact.DenseTimeline

@[expose] public section

/-! The ordinary sequence of batches starts at the already placed stars and reaches every retained vertex. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

noncomputable section

namespace Front

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {r : V} {M : ℕ} {L : TreeLayers T r M} {region marks : Finset V} {common : Bool}
  (F : Front L region marks common)

def before (i : ℕ) := F.start ∪ F.waiting.filter (fun v => L.time marks v < i)

theorem before_zero : F.before 0 = F.start := by simp [before]

theorem before_last : F.before (2*M) = region := by
  ext v
  simp only [before,mem_union,mem_filter,L.time_lt marks v, and_true,waiting,mem_sdiff]
  exact ⟨fun h => h.elim (fun hv => F.start_sub hv) And.left,
    fun hv => or_iff_not_imp_left.mpr (fun h => ⟨hv,h⟩)⟩

theorem before_next (i) : F.before (i+1) = F.batch i ∪ F.before i := by
  ext v
  simp only [before,batch,mem_union,mem_filter,Nat.lt_succ_iff,le_iff_eq_or_lt]
  tauto

theorem before_subset (i) : F.before i ⊆ region :=
  union_subset F.start_sub ((filter_subset _ _).trans sdiff_subset)

theorem before_fresh (v) (hv : v ∈ F.waiting) : v ∉ F.before (L.time marks v) := by
  intro h
  rcases mem_union.mp h with h|h
  · exact (mem_sdiff.mp hv).2 h
  · exact (lt_irrefl _) (mem_filter.mp h).2

theorem before_earlier (v) (hv : v ∈ F.waiting) (w) (hw : w ∈ F.before (L.time marks v)) :
    L.level w ≤ L.level v := by
  rcases mem_union.mp hw with h|h
  · exact (F.level h).trans (F.waiting_pos hv)
  · exact le_of_not_gt (fun hn => (L.time_strict marks hn).not_ge (mem_filter.mp h).2.le)

theorem before_parent (v) (hv : v ∈ F.waiting) (u) (hp : L.parent v = some u) (hu : u ∈ region) :
    u ∈ F.before (L.time marks v) := by
  by_cases h : u ∈ F.start
  · exact mem_union_left _ h
  exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,h⟩,L.time_strict marks
    (by rw [L.succ _ _ (F.waiting_outside hv) hp]; omega)⟩)

theorem timeline (hParent : ∀ v ∈ region, v ∉ L.core → ∀ u, L.parent v = some u → u ∈ region) :
    F.Timeline F.before where
  fresh := F.before_fresh
  parent := fun v hv u hp => F.before_parent v hv u hp
    (hParent v (mem_sdiff.mp hv).1 (F.waiting_outside hv) u hp)
  earlier := fun v hv w hw _ => F.before_earlier v hv w hw
  high := fun v hv u hp _ => hParent v (mem_sdiff.mp hv).1 (F.waiting_outside hv) u hp

end Front

end

end HarmoniousTrees.CompactDense
