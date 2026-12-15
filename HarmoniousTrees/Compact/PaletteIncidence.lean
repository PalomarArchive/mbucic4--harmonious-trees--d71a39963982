module

public import HarmoniousTrees.Compact.Segments
public import HarmoniousTrees.TradePlacement

@[expose] public section

/-! Counting the incidences of one trade segment with a fixed path segment. -/

namespace HarmoniousTrees.Compact

open Finset TradePlacement

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private theorem add_mem_shiftSegment_iff {r : ℕ} {x a b h : G} :
    x + a ∈ shiftSegment r b h ↔ x ∈ shiftSegment r (b - a) h := by
  simp only [shiftSegment, mem_image]
  constructor <;> rintro ⟨j, hj, he⟩ <;> refine ⟨j, hj, ?_⟩
  · calc
      _ = b + j • h - a := by abel
      _ = _ := by rw [he, add_sub_cancel_right]
  · calc
      _ = (b - a + j • h) + a := by abel
      _ = _ := by rw [he]

/-- A label which participates in an incidence must lie in a segment-difference set,
and contributes at most one hit when the increments pass the intersection test. -/
theorem trade_segment_incidence_le_of_intersection (r : ℕ) (x y h step : G) (labels sites : Finset G)
    (hSites : sites ⊆ shiftSegment r x h)
    (hIntersection : ∀ a, (shiftSegment r x h ∩ shiftSegment r a step).card ≤ 1)
    (μ : G → ℝ) {M : ℝ} (hNonneg : ∀ a, 0 ≤ μ a) (hWeight : ∀ a ∈ labels, μ a ≤ M) :
    (∑ a ∈ labels, μ a * ((sites.filter fun z => z + a ∈ shiftSegment r y step).card : ℝ)) ≤
      M * ((labels ∩ badShifts (shiftSegment r x h) (shiftSegment r y step)).card : ℝ) := by
  classical
  let T := shiftSegment r x h
  let S := shiftSegment r y step
  let D := badShifts T S
  let hits (a : G) := sites.filter (fun z => z + a ∈ S)
  have hCard (a : G) : (hits a).card ≤ 1 := by
    apply (card_le_card (t := T ∩ shiftSegment r (y - a) step) ?_).trans
      (hIntersection (y - a))
    intro z hz
    obtain ⟨hSite, hPath⟩ := mem_filter.mp hz
    exact mem_inter.mpr ⟨hSites hSite, add_mem_shiftSegment_iff.mp hPath⟩
  have hEmpty (a : G) (ha : a ∉ D) : hits a = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hSite, hPath⟩ := mem_filter.mp hz
    exact ha (mem_image.mpr ⟨(z + a, z), mem_product.mpr ⟨hPath, hSites hSite⟩, by dsimp; abel⟩)
  change (∑ a ∈ labels, μ a * ((hits a).card : ℝ)) ≤ M * ((labels ∩ D).card : ℝ)
  calc
    _ = ∑ a ∈ labels ∩ D, μ a * ((hits a).card : ℝ) := by
      apply (sum_subset inter_subset_left ?_).symm
      intro a ha haD
      have hNot : a ∉ D := fun h => haD (mem_inter.mpr ⟨ha, h⟩)
      simp [hEmpty a hNot]
    _ ≤ ∑ _a ∈ labels ∩ D, M := by
      apply sum_le_sum
      intro a ha
      have hOne : ((hits a).card : ℝ) ≤ 1 := by exact_mod_cast hCard a
      have hBound := mul_le_mul_of_nonneg_left hOne (hNonneg a)
      rw [mul_one] at hBound
      exact hBound.trans (hWeight a (mem_inter.mp ha).1)
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

theorem trade_segment_incidence_le (r : ℕ) (x y h step : G) (labels sites : Finset G)
    (hSites : sites ⊆ shiftSegment r x h)
    (hAvoid : ∀ j : ℕ, 1 ≤ j → j ≤ r → ∀ k : ℤ, -(r : ℤ) ≤ k → k ≤ r → j • h ≠ k • step)
    (μ : G → ℝ) {M : ℝ} (hNonneg : ∀ a, 0 ≤ μ a) (hWeight : ∀ a ∈ labels, μ a ≤ M) :
    (∑ a ∈ labels, μ a * ((sites.filter fun z => z + a ∈ shiftSegment r y step).card : ℝ)) ≤
      M * ((labels ∩ badShifts (shiftSegment r x h) (shiftSegment r y step)).card : ℝ) :=
  trade_segment_incidence_le_of_intersection r x y h step labels sites hSites
    (fun a => shift_segments_intersect_at_most_once r x a h step hAvoid) μ hNonneg hWeight

theorem covered_trade_incidence_le {J : Type*} [Fintype J]
    (r : ℕ) (centre step : G) (base increment : J → G) (labels sites : Finset G)
    (hCover : sites ⊆ univ.biUnion (fun j => shiftSegment r (base j) (increment j)))
    (hIntersection : ∀ j a, (shiftSegment r (base j) (increment j) ∩ shiftSegment r a step).card ≤ 1)
    (μ : G → ℝ) {M B : ℝ} (hNonneg : ∀ a, 0 ≤ μ a) (hWeight : ∀ a ∈ labels, μ a ≤ M)
    (hM : 0 ≤ M)
    (hProbe : ∀ j, ((labels ∩ badShifts (shiftSegment r (base j) (increment j))
      (shiftSegment r centre step)).card : ℝ) ≤ B) :
    (∑ a ∈ labels, μ a * ((sites.filter (fun z => z + a ∈ shiftSegment r centre step)).card : ℝ)) ≤
      (Fintype.card J : ℝ) * M * B := by
  classical
  let localSites (j : J) := sites ∩ shiftSegment r (base j) (increment j)
  let hits (s : Finset G) (a : G) := s.filter (fun z => z + a ∈ shiftSegment r centre step)
  have hLocal (a : G) : (hits sites a).card ≤ ∑ j, (hits (localSites j) a).card := by
    apply (card_le_card (t := univ.biUnion (fun j => hits (localSites j) a)) ?_).trans card_biUnion_le
    intro z hz
    obtain ⟨hSite, hTest⟩ := mem_filter.mp hz
    obtain ⟨j, hj, hIn⟩ := mem_biUnion.mp (hCover hSite)
    exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨mem_inter.mpr ⟨hSite, hIn⟩, hTest⟩⟩
  change (∑ a ∈ labels, μ a * ((hits sites a).card : ℝ)) ≤ _
  calc
    _ ≤ ∑ a ∈ labels, μ a * (∑ j, ((hits (localSites j) a).card : ℝ)) :=
      sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hLocal a) (hNonneg a))
    _ = ∑ j, ∑ a ∈ labels, μ a * ((hits (localSites j) a).card : ℝ) := by
      simp only [mul_sum]
      rw [sum_comm]
    _ ≤ ∑ _j : J, M * B := by
      apply sum_le_sum
      intro j _
      exact (trade_segment_incidence_le_of_intersection r (base j) centre (increment j) step labels
        (localSites j) inter_subset_right (hIntersection j) μ hNonneg hWeight).trans
          (mul_le_mul_of_nonneg_left (hProbe j) hM)
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, mul_assoc]

end HarmoniousTrees.Compact
