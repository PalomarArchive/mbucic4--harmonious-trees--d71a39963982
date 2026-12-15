module

public import HarmoniousTrees.Compact.PaletteMoves

@[expose] public section

/-! Express the path segment bounds as weighted row and colour incidences. -/

namespace HarmoniousTrees.Compact

open Finset

variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype I]

theorem row_segment_incidence_sum (shift : I → G) (μ : I → ℝ)
    (sites deletedRows deletedColours : Finset G) :
    (∑ x ∈ sites, if x ∈ deletedRows then 0 else
      shiftAverage shift μ (fun y => if y ∈ deletedColours then 1 else 0) x) =
      ∑ i, μ i * ((deletedColours.filter (fun y => y - shift i ∈ sites ∧ y - shift i ∉ deletedRows)).card : ℝ) := by
  classical
  have hStep (x : G) :
      (if x ∈ deletedRows then 0 else shiftAverage shift μ (fun y => if y ∈ deletedColours then 1 else 0) x) =
        ∑ i, μ i * (if x + shift i ∈ deletedColours ∧ x ∉ deletedRows then 1 else 0) := by
    by_cases hx : x ∈ deletedRows <;> simp [shiftAverage, hx]
  simp_rw [hStep]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum]
  congr 1
  let sources := sites.filter (fun x => x + shift i ∈ deletedColours ∧ x ∉ deletedRows)
  let targets := deletedColours.filter (fun y => y - shift i ∈ sites ∧ y - shift i ∉ deletedRows)
  have hImage : sources.image (fun x => x + shift i) = targets := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨hxS, hxT, hxLive⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hxT, by simpa only [add_sub_cancel_right] using And.intro hxS hxLive⟩
    · intro hy
      obtain ⟨hyT, hyS, hyLive⟩ := mem_filter.mp hy
      exact mem_image.mpr ⟨y - shift i, mem_filter.mpr
        ⟨hyS, by simpa only [sub_add_cancel] using And.intro hyT hyLive⟩, sub_add_cancel ..⟩
  rw [← sum_filter]
  change (∑ _ ∈ sources, (1 : ℝ)) = (targets.card : ℝ)
  rw [← hImage, card_image_of_injective _ (add_left_injective _)]
  simp

theorem column_segment_incidence_sum (shift : I → G) (μ : I → ℝ)
    (sites deletedRows : Finset G) :
    (∑ y ∈ sites, shiftAverage (fun i => -shift i) μ (fun x => if x ∈ deletedRows then 1 else 0) y) =
      ∑ i, μ i * ((deletedRows.filter (fun x => x + shift i ∈ sites)).card : ℝ) := by
  classical
  simp only [shiftAverage, ← sub_eq_add_neg]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum]
  congr 1
  let sources := sites.filter (fun y => y - shift i ∈ deletedRows)
  let targets := deletedRows.filter (fun x => x + shift i ∈ sites)
  have hImage : sources.image (fun y => y - shift i) = targets := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨hyS, hyT⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hyT, by rwa [sub_add_cancel]⟩
    · intro hx
      obtain ⟨hxT, hxS⟩ := mem_filter.mp hx
      exact mem_image.mpr ⟨x + shift i, mem_filter.mpr ⟨hxS, by rwa [add_sub_cancel_right]⟩, add_sub_cancel_right ..⟩
  rw [← sum_filter]
  change (∑ _ ∈ sources, (1 : ℝ)) = (targets.card : ℝ)
  have hInj : Function.Injective (fun y : G => y - shift i) := (Equiv.subRight (shift i)).injective
  rw [← hImage, card_image_of_injective _ hInj]
  simp

theorem weighted_label_hits_le (label : I → G) (hInj : Function.Injective label) (μ : I → ℝ)
    (test : Finset G) {M : ℝ} (hM : ∀ i, μ i ≤ M) :
    (∑ i, if label i ∈ test then μ i else 0) ≤ M * ((univ.image label ∩ test).card : ℝ) := by
  classical
  let hits := (univ : Finset I).filter (fun i => label i ∈ test)
  have hImage : hits.image label = univ.image label ∩ test := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ _), (mem_filter.mp hi).2⟩
    · intro hy
      obtain ⟨hy, ht⟩ := mem_inter.mp hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, ht⟩, rfl⟩
  have hCount : hits.card = (univ.image label ∩ test).card := by rw [← hImage, card_image_of_injective _ hInj]
  rw [← sum_filter]
  calc
    _ ≤ ∑ _i ∈ hits, M := sum_le_sum (fun i _ => hM i)
    _ = _ := by simp only [sum_const, nsmul_eq_mul, hCount, mul_comm]

end HarmoniousTrees.Compact
