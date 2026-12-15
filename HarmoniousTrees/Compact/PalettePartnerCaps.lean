module

public import HarmoniousTrees.Compact.Segments
public import HarmoniousTrees.Compact.PaletteIncidenceBounds

@[expose] public section

/-! Each new observation can meet only the earlier labels in one shifted path segment. -/

namespace HarmoniousTrees.Compact

open Finset

variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq I]

theorem shiftSegment_image_add (r : ℕ) (b d a : G) :
    (shiftSegment r b d).image (fun x => x + a) = shiftSegment r (b + a) d := by
  rw [shiftSegment, shiftSegment, image_image]
  apply image_congr
  intro j _
  simp only [Function.comp_apply]
  abel

theorem shiftSegment_image_reflect (r : ℕ) (b d a : G) :
    (shiftSegment r b d).image (fun x => a - x) = shiftSegment r (a - b - r • d) d := by
  rw [← shiftSegment_neg r (a - b) d, shiftSegment, shiftSegment, image_image]
  apply image_congr
  intro j _
  change a - (b + j • d) = a - b + j • (-d)
  rw [smul_neg]
  abel

theorem palette_partners_translate_le (available : Finset I) (label : I → G)
    (hLabel : Set.InjOn label available) (inventory : Finset G) (hInv : available.image label ⊆ inventory)
    (r : ℕ) (centre step a : G) {B : ℕ}
    (hBound : ∀ b, (inventory ∩ shiftSegment r b step).card ≤ B)
    (test : I → Prop) [DecidablePred test]
    (hTest : ∀ i ∈ available, test i → label i + a ∈ shiftSegment r centre step) :
    (available.filter test).card ≤ B := by
  let target := shiftSegment r (centre + -a) step
  have h : ∀ i ∈ available, test i → label i ∈ target := by
    intro i hi hp
    rw [show target = _ from (shiftSegment_image_add r centre step (-a)).symm]
    exact mem_image.mpr ⟨label i + a, hTest i hi hp, by simp⟩
  refine (filter_card_le_probe_intersection available label hLabel target test h).trans ?_
  exact (card_le_card (inter_subset_inter hInv (Subset.refl _))).trans (hBound _)

theorem palette_partners_reflect_le (available : Finset I) (label : I → G)
    (hLabel : Set.InjOn label available) (inventory : Finset G) (hInv : available.image label ⊆ inventory)
    (r : ℕ) (centre step a : G) {B : ℕ}
    (hBound : ∀ b, (inventory ∩ shiftSegment r b step).card ≤ B)
    (test : I → Prop) [DecidablePred test]
    (hTest : ∀ i ∈ available, test i → a - label i ∈ shiftSegment r centre step) :
    (available.filter test).card ≤ B := by
  let target := shiftSegment r (a - centre - r • step) step
  have h : ∀ i ∈ available, test i → label i ∈ target := by
    intro i hi hp
    rw [show target = _ from (shiftSegment_image_reflect r centre step a).symm]
    exact mem_image.mpr ⟨a - label i, hTest i hi hp, by simp⟩
  refine (filter_card_le_probe_intersection available label hLabel target test h).trans ?_
  exact (card_le_card (inter_subset_inter hInv (Subset.refl _))).trans (hBound _)

end HarmoniousTrees.Compact
