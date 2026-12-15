module

public import HarmoniousTrees.Compact.PathMenuCompatibility
public import HarmoniousTrees.Compact.ExactPlacedBlocks

@[expose] public section

/-! The offsets for six-edge paths fit the affine block separation conditions. -/

open Finset

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {n : ℕ} [NeZero n]

def densePathLabelSteps : Finset (ZMod n) := {0,2,4,6}
def densePathUsedSteps : Finset (ZMod n) := {0,2,4}
def densePathColorSteps : Finset (ZMod n) := {0,2}

theorem zero_mem_densePathUsedSteps : 0 ∈ densePathUsedSteps (n := n) := mem_insert_self _ _

theorem densePathUsedSteps_subset : densePathUsedSteps (n := n) ⊆ densePathLabelSteps (n := n) := by
  intro x hx
  simp only [densePathLabelSteps,densePathUsedSteps,mem_insert,mem_singleton] at *
  tauto

private theorem small_natCast_card (s : Finset ℕ) (h : ∀ x ∈ s, x<n) :
    (s.image (fun x : ℕ => (x : ZMod n))).card = s.card := by
  apply card_image_of_injOn
  intro x hx y hy he
  simpa only [ZMod.val_natCast_of_lt (h x hx),ZMod.val_natCast_of_lt (h y hy)] using congrArg ZMod.val he

theorem densePathStep_cards (hn : 6<n) :
    (densePathLabelSteps (n := n)).card = 4 ∧ (densePathUsedSteps (n := n)).card = 3 ∧
      (densePathColorSteps (n := n)).card = 2 := by
  have hL := small_natCast_card (n := n) ({0,2,4,6} : Finset ℕ) (by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega)
  have hU := small_natCast_card (n := n) ({0,2,4} : Finset ℕ) (by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> omega)
  have hC := small_natCast_card (n := n) ({0,2} : Finset ℕ) (by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl <;> omega)
  have hL' : ({0,2,4,6} : Finset ℕ).card = 4 := by decide
  have hU' : ({0,2,4} : Finset ℕ).card = 3 := by decide
  have hC' : ({0,2} : Finset ℕ).card = 2 := by decide
  refine ⟨?_,?_,?_⟩
  · simpa only [densePathLabelSteps,image_insert,image_singleton,Nat.cast_ofNat,Nat.cast_zero,hL'] using hL
  · simpa only [densePathUsedSteps,image_insert,image_singleton,Nat.cast_ofNat,Nat.cast_zero,hU'] using hU
  · simpa only [densePathColorSteps,image_insert,image_singleton,Nat.cast_ofNat,Nat.cast_zero,hC'] using hC

private theorem label_blockers_in_window :
    ((blockingOffsets (densePathLabelSteps (n := n))).image Neg.neg) ⊆ blockLabelWindow n := by
  intro z hz
  obtain ⟨e,he,rfl⟩ := mem_image.mp hz
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp (mem_erase.mp he).2
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  simp only [densePathLabelSteps,mem_insert,mem_singleton] at hx hy
  simp only [blockLabelWindow,mem_insert,mem_singleton]
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  all_goals first
    | (left; ring_nf <;> rfl)
    | (right; left; ring_nf <;> rfl)
    | (right; right; left; ring_nf <;> rfl)
    | (right; right; right; left; ring_nf <;> rfl)
    | (right; right; right; right; left; ring_nf <;> rfl)
    | (right; right; right; right; right; left; ring_nf <;> rfl)
    | (right; right; right; right; right; right; ring_nf <;> rfl)

private theorem negative_label_offsets_in_window : (densePathLabelSteps (n := n)).image Neg.neg ⊆ blockLabelWindow n := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  simp only [densePathLabelSteps,mem_insert,mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> simp [blockLabelWindow]

private theorem color_blockers_in_window :
    ((blockingOffsets (densePathColorSteps (n := n))).image Neg.neg) ⊆ ({0,2,-2} : Finset (ZMod n)) := by
  intro z hz
  obtain ⟨e,he,rfl⟩ := mem_image.mp hz
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp (mem_erase.mp he).2
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  simp only [densePathColorSteps,mem_insert,mem_singleton] at hx hy
  simp only [mem_insert,mem_singleton]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  all_goals first | (left; ring_nf <;> rfl) | (right; left; ring_nf <;> rfl) | (right; right; ring_nf <;> rfl)

theorem densePath_menu_shifts_in_block_window (i j : Fin 3) :
    pathMenuShifts (densePathLabelSteps (n := n)) densePathColorSteps i j ⊆ blockPartShifts n i j := by
  fin_cases i <;> fin_cases j <;> simp [pathMenuShifts,blockPartShifts,blockLabelWindow]
  · exact insert_subset_iff.mpr ⟨mem_insert_self _ _,label_blockers_in_window (n := n)⟩
  · exact insert_subset_iff.mpr ⟨mem_insert_self _ _,negative_label_offsets_in_window (n := n)⟩
  · exact insert_subset_iff.mpr ⟨mem_insert_self _ _,color_blockers_in_window (n := n)⟩

end

end HarmoniousTrees.CompactDense
