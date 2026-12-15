module

public import HarmoniousTrees.Compact.DenseCommonMarks
public import HarmoniousTrees.Compact.DenseStageSupply

@[expose] public section

/-! The vertices left after the star assignments and the subset eligible for matching. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {r : V} {M : ℕ} {L : TreeLayers T r M} {region marks : Finset V} {common : Bool}

structure Front (L : TreeLayers T r M) (region marks : Finset V) (common : Bool) where
  stars : Finset V
  placed : Finset V
  stars_sub : stars ⊆ L.stars region marks
  placed_sub : placed ⊆ L.common region marks
  only : common = false → placed = ∅
  adjacent : common = true → ∀ v ∈ marks, T.Adj r v

namespace Front

variable (F : Front L region marks common)

def start := L.small region ∪ F.stars ∪ F.placed
def waiting := region \ F.start
def eligible := F.waiting \ (L.exceptional ∪ L.stars region marks ∪ (if common then marks else ∅))

theorem base : L.small region ⊆ F.start := subset_union_left.trans subset_union_left

theorem start_sub : F.start ⊆ region :=
  union_subset (union_subset inter_subset_left (F.stars_sub.trans (L.stars_sub region marks)))
    (fun _ h => (mem_filter.mp (F.placed_sub h)).2.1)

theorem root_mem (hr : r ∈ region) : r ∈ F.start := F.base (L.small_mem _ hr)

theorem placed_marks : F.placed ⊆ marks := fun _ h => (mem_filter.mp (F.placed_sub h)).1

theorem placed_outside : Disjoint F.placed L.core :=
  disjoint_left.mpr fun _ h => (mem_filter.mp (F.placed_sub h)).2.2.1

theorem stars_unmarked : Disjoint F.stars marks :=
  Disjoint.mono_left F.stars_sub (L.stars_unmarked region marks)

theorem stars_outside : Disjoint F.stars L.core :=
  Disjoint.mono_left F.stars_sub (L.stars_outside region marks)

theorem level {v} (hv : v ∈ F.start) : L.level v ≤ 1 := by
  rcases mem_union.mp hv with h|h
  · rcases mem_union.mp h with h|h
    · exact ((L.zero v).mpr (mem_inter.mp h).2).le.trans (by decide)
    · exact (L.stars_level region marks (F.stars_sub h)).le
  · by_cases he : common = false
    · simp [F.only he] at h
    · have he : common = true := Bool.eq_true_of_not_eq_false he
      exact (L.common_parent region marks (F.adjacent he) (F.placed_sub h)).2.le

theorem waiting_outside {v} (hv : v ∈ F.waiting) : v ∉ L.core := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hv
  exact fun h => hb (F.base (mem_inter.mpr ⟨ha,h⟩))

theorem waiting_pos {v} (hv : v ∈ F.waiting) : 1 ≤ L.level v :=
  Nat.pos_of_ne_zero (fun h => F.waiting_outside hv ((L.zero v).mp h))

theorem waiting_card : F.waiting.card + F.start.card = region.card :=
  card_sdiff_add_card_eq_card F.start_sub

theorem start_card :
    F.start.card = (L.small region).card + F.stars.card + F.placed.card := by
  have hD : Disjoint (L.small region) F.stars :=
    Disjoint.mono_left inter_subset_right F.stars_outside.symm
  have hE : Disjoint (L.small region ∪ F.stars) F.placed := disjoint_union_left.mpr
    ⟨Disjoint.mono_left inter_subset_right F.placed_outside.symm,Disjoint.mono_right F.placed_marks F.stars_unmarked⟩
  rw [start,card_union_of_disjoint hE,card_union_of_disjoint hD]

theorem waiting_unmarked (hm : marks ⊆ region) :
    (F.waiting \ marks).card + marks.card + F.stars.card ≤ region.card := by
  have hSub : (F.waiting \ marks) ∪ marks ∪ F.stars ⊆ region :=
    union_subset (union_subset (sdiff_subset.trans sdiff_subset) hm) (F.stars_sub.trans (L.stars_sub _ _))
  have hD : Disjoint (F.waiting \ marks) F.stars := by
    apply disjoint_left.mpr
    intro v hv hs
    exact (mem_sdiff.mp (mem_sdiff.mp hv).1).2 (mem_union_left _ (mem_union_right _ hs))
  have h := card_le_card hSub
  rwa [card_union_of_disjoint (disjoint_union_left.mpr ⟨hD,F.stars_unmarked.symm⟩),
    card_union_of_disjoint sdiff_disjoint] at h

theorem missed :
    F.waiting.card - F.eligible.card ≤ L.core.card +
      ((L.stars region marks).card - F.stars.card) +
      (if common then marks.card - F.placed.card else 0) := by
  let bad := L.exceptional ∪ (L.stars region marks \ F.stars) ∪
    (if common then marks \ F.placed else ∅)
  have hs : F.waiting ⊆ F.eligible ∪ bad := by
    intro v hv
    have hn := (mem_sdiff.mp hv).2
    have h₁ : v ∉ F.stars := fun h => hn (mem_union_left _ (mem_union_right _ h))
    have h₂ : v ∉ F.placed := fun h => hn (mem_union_right _ h)
    unfold eligible bad
    rcases Bool.eq_false_or_eq_true common with he|he <;> simp only [he,↓reduceIte,mem_union,mem_sdiff,notMem_empty,
      Bool.false_eq_true,h₁,h₂,hv] <;> tauto
  have hBad : bad.card ≤ L.core.card + ((L.stars region marks).card - F.stars.card) +
      (if common then marks.card - F.placed.card else 0) := by
    apply (card_union_le _ _).trans
    apply Nat.add_le_add
    · apply (card_union_le _ _).trans
      rw [card_sdiff_of_subset F.stars_sub]
      exact Nat.add_le_add_right L.exceptional_card _
    · split <;> simp [card_sdiff_of_subset F.placed_marks]
  have := (card_le_card hs).trans (card_union_le _ _)
  omega

end Front

end

end HarmoniousTrees.CompactDense
