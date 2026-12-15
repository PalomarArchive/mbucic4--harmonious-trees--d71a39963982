module

public import HarmoniousTrees.Compact.DensePathState
public import HarmoniousTrees.Compact.DensePathCounts

@[expose] public section

/-! Old occupied sites bound the losses in all three parts of the closing path matching. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

open PathDraw

noncomputable section

open scoped symmDiff

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {T : SimpleGraph V} [DecidableRel T.Adj] {path : I × Fin 7 ↪ V} {A : Finset V}
  {n e : ℕ} [NeZero n] {f : V → ZMod n} {d : ZMod n → PathCoin}

namespace PathState

variable (H : PathState T path A d f)

include H

theorem heads_lost (hSize : Sizes d (Fintype.card I) e) :
    (starts d \ pathHeads path f).card ≤ expense d T A f + e := by
  have hBad : pathHeads path f \ starts d ⊆ A.image f ∩ Y d := by
    intro x hx
    obtain ⟨hh,hn⟩ := mem_sdiff.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hh
    exact mem_inter.mpr ⟨mem_image_of_mem f (show path (i,0) ∈ A from H.even i 0),
      (mem_union.mp (H.good i)).resolve_left hn⟩
  have h₁ := card_sdiff_add_card_inter (pathHeads path f) (starts d)
  have h₂ := card_sdiff_add_card_inter (starts d) (pathHeads path f)
  rw [inter_comm] at h₂
  have := card_le_card hBad
  have := H.head_count
  have := hSize.few
  unfold expense
  omega

theorem labels_lost :
    (Y d \ (pathUnusedLabels path f \ univ.image (densePathEven (pathHeads path f)))).card ≤
      expense d T A f := by
  unfold expense
  apply le_trans _ (Nat.le_add_right _ _)
  apply card_le_card
  intro x hx
  obtain ⟨hy,hx⟩ := mem_sdiff.mp hx
  refine mem_inter.mpr ⟨?_,hy⟩
  by_cases he : x ∈ univ.image (densePathEven (pathHeads path f))
  · obtain ⟨u,_,rfl⟩ := mem_image.mp he
    exact (H.even_image u).1
  by_contra hn
  exact hx (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun h => hn (image_mono f H.base h)⟩,he⟩)

theorem colours_lost (hSize : Sizes d (Fintype.card I) e)
    (hC : (pathUnusedColours T path f).card = 6*(pathHeads path f).card) :
    (colours d ∆ pathUnusedColours T path f).card ≤ 2*(expense d T A f + 1) + 2*e := by
  let C := pathUnusedColours T path f
  let z := reservedColour T (pathBase path) 2 f
  let U := denseUsedColours T A f ∩ colours d
  have hSub : colours d \ C ⊆ insert z U := by
    intro x hx
    obtain ⟨hx,hNot⟩ := mem_sdiff.mp hx
    by_cases he : x=z
    · exact mem_insert.mpr (.inl he)
    refine mem_insert_of_mem (mem_inter.mpr ⟨?_,hx⟩)
    apply H.used_sub
    by_contra hn
    exact hNot (mem_sdiff.mpr ⟨mem_erase.mpr ⟨he,mem_univ _⟩,hn⟩)
  have hLoss : (colours d \ C).card ≤ U.card + 1 := (card_le_card hSub).trans (card_insert_le _ _)
  have h₁ := card_sdiff_add_card_inter (colours d) C
  have h₂ := card_sdiff_add_card_inter C (colours d)
  rw [inter_comm] at h₂
  rw [H.head_count] at hC
  change C.card = _ at hC
  have := hSize.plentiful
  have hu : U.card ≤ expense d T A f := Nat.le_add_left _ _
  rw [symmDiff_def]
  apply (card_union_le _ _).trans
  change (colours d \ C).card + (C \ colours d).card ≤ _
  omega

end PathState

end

end HarmoniousTrees.CompactDense
