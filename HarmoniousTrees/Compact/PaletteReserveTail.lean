module

public import HarmoniousTrees.Compact.PaletteReserveList
public import HarmoniousTrees.Compact.PaletteDeletionUnion
public import HarmoniousTrees.Compact.PaletteProbeSets

@[expose] public section

/-! Simultaneously bound the incidences caused by translating all the reserve cycles. -/

namespace HarmoniousTrees.Compact

open Finset TradePlacement

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {n D r : ℕ} [NeZero n]

abbrev PaletteSegmentTest (n D : ℕ) := Bool × Fin D × ZMod n

def paletteSegmentAt (n r : ℕ) (j : Fin D) (x : ZMod n) : Finset (ZMod n) :=
  shiftSegment r x ((r ^ j.val : ℕ) : ZMod n)

def paletteProbeShift (shift : I → ZMod n) (side : Bool) (i : I) : ZMod n :=
  if side then -shift i else shift i

theorem paletteProbeShift_injective (shift : I → ZMod n) (hi : Function.Injective shift)
    (side : Bool) : Function.Injective (paletteProbeShift shift side) := by
  cases side
  · exact hi
  · exact neg_injective.comp hi

theorem palette_segment_test_card :
    Fintype.card (PaletteSegmentTest n D) ≤ 2 * D * n ^ 2 := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  simp only [PaletteSegmentTest, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    ZMod.card, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by nlinarith)

theorem palette_shift_probe_bound (shift : I → ZMod n) {B : ℝ}
    (h : ∀ j : Fin D, ∀ h x, (((univ : Finset I).image shift ∩
      paletteDifferenceProbe r ((r ^ j.val : ℕ) : ZMod n) h x).card : ℝ) ≤ B)
    (side : Bool) (j : Fin D) (h' x y : ZMod n) :
    (((univ : Finset I).image (paletteProbeShift shift side) ∩
      badShifts (shiftSegment r x h') (paletteSegmentAt n r j y)).card : ℝ) ≤ B := by
  unfold paletteSegmentAt
  rw [badShifts_shiftSegment]
  cases side
  · exact h j h' (y-x)
  · let S := paletteDifferenceProbe r ((r ^ j.val : ℕ) : ZMod n) h' (y-x)
    let negative := (univ : Finset I).image (paletteProbeShift shift true)
    have hSub : (negative ∩ S).image (fun a => -a) ⊆
        (univ : Finset I).image shift ∩ S.image (fun a => -a) := by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      obtain ⟨hn,hs⟩ := mem_inter.mp hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      exact mem_inter.mpr ⟨mem_image.mpr ⟨i,hi,by simp [paletteProbeShift]⟩,mem_image_of_mem _ hs⟩
    have hCard := card_le_card hSub
    rw [card_image_of_injective _ neg_injective] at hCard
    change ((negative ∩ S).card : ℝ) ≤ B
    refine (Nat.cast_le.mpr hCard).trans ?_
    dsimp only [S]
    rw [paletteDifferenceProbe_negate]
    exact h j h' _

noncomputable def paletteReserveBound (n D r : ℕ) (w B M : ℝ) :=
  w * (2 * ((n : ℝ) / w ^ 21) * (r + 1) / n) +
    (4 * Real.log (n : ℝ)) * ((8 * (D : ℝ) + 8) * M * B) / Real.log w

namespace PaletteReserveList

variable {shift : I → ZMod n} {q : I → ℕ} {w : ℝ} (R : PaletteReserveList shift q D r w)

theorem weighted_probe_cap (hShift : Function.Injective shift) (μ : I → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (hWeight : ∀ i, μ i ≤ M)
    (hOccupancy : ∀ j : Fin D, ∀ h x, (((univ : Finset I).image shift ∩
      paletteDifferenceProbe r ((r ^ j.val : ℕ) : ZMod n) h x).card : ℝ) ≤ B)
    (side : Bool) (j : Fin D) (x : ZMod n) (k : ℕ) (z : ZMod n) :
    weightedShiftVisits (reserveCycleShapes R.cycles k side) μ
      (translatedSegmentProbe (paletteSegmentAt n r j x) (paletteProbeShift shift side)) z ≤
      (8 * (D : ℝ) + 8) * M * B := by
  obtain ⟨cover,hLen,hGood,hCover⟩ := R.shapes_cover k side
  refine (weightedShiftVisits_segment_le r x ((r ^ j.val : ℕ) : ZMod n)
    (reserveCycleShapes R.cycles k side) z _ (paletteProbeShift_injective shift hShift side)
    μ hM hμ hWeight cover hCover (fun p hp => hGood p hp j)
      (fun p _ => palette_shift_probe_bound shift hOccupancy side j p.2 _ _)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hLen) hM) hB

set_option maxHeartbeats 550000 in
theorem exists_good_translation (initial : Bool → Finset (ZMod n)) {b : ℕ}
    (hInitial : ∀ j, (initial j).card ≤ b) (hw : 3 ≤ w)
    (hb : (b : ℝ) ≤ 2 * (n : ℝ) / w ^ 36) (hR : (r : ℝ) ≤ 2 * w)
    (hLarge : 8 * (8 * (D : ℝ) + 12) ≤ w) (hSum : ∑ i, q i ≤ n)
    (hLog : 1 ≤ Real.log w) (hn : 2 * D < n ^ 2)
    (hShift : Function.Injective shift) (μ : I → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hTotal : ∑ i, μ i = 1)
    {M B : ℝ} (hM : 0 < M) (hB : 0 < B) (hWeight : ∀ i, μ i ≤ M)
    (hOccupancy : ∀ j : Fin D, ∀ h x, (((univ : Finset I).image shift ∩
      paletteDifferenceProbe r ((r ^ j.val : ℕ) : ZMod n) h x).card : ℝ) ≤ B) :
    ∃ history : Fin R.size → ZMod n, legalReserveHistory initial (reserveCycleShapes R.cycles) R.size history ∧
      ∀ side (j : Fin D) (x : ZMod n),
        weightedSiteProbe μ (translatedSegmentProbe (paletteSegmentAt n r j x) (paletteProbeShift shift side))
          ((placedPaletteEntries R.cycles history).map (paletteEntrySite side)).toFinset ≤
        paletteReserveBound n D r w B M := by
  classical
  let shape := reserveCycleShapes R.cycles
  let probe (c : PaletteSegmentTest n D) :=
    translatedSegmentProbe (paletteSegmentAt n r c.2.1 c.2.2) (paletteProbeShift shift c.1)
  let H := (8 * (D : ℝ) + 8) * M * B
  have hw₀ : 0 < w := by linarith
  have hn₀ : 0 < n := Nat.pos_of_ne_zero (NeZero.ne _)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₀
  have hFail : (∑ _ : PaletteSegmentTest n D, Real.exp (-(4 * Real.log (n : ℝ)))) < 1 := by
    refine (palette_probe_failure_bound hn₀ palette_segment_test_card).trans_lt ?_
    exact (div_lt_one (by positivity : 0 < (n : ℝ) ^ 2)).mpr (by exact_mod_cast hn)
  obtain ⟨history, hLegal, hTail⟩ := exists_reserve_with_weighted_probes initial shape R.size
    (R.placement_budget initial hInitial hw hb hR hLarge hSum)
    μ hμ hTotal Prod.fst probe (fun _ => r + 1)
    (fun c i => (translatedSegmentProbe_card _ _ i).le.trans (shiftSegment_card_le _ _ _))
    (fun _ => H) (fun _ => by dsimp only [H]; positivity)
    (fun c k z => R.weighted_probe_cap hShift μ hμ hM.le hB.le hWeight hOccupancy c.1 c.2.1 c.2.2 k z)
    hw₀ hLog (fun _ => 4 * Real.log (n : ℝ)) hFail
  refine ⟨history,hLegal,fun side j x => ?_⟩
  have hBound := placed_entry_probe_le_history R.cycles history side μ hμ (probe (side,j,x))
  refine (hBound.trans (hTail (side,j,x)).le).trans ?_
  have hCard : ((∑ k ∈ range R.size, (shape k side).card : ℕ) : ℝ) ≤ (n : ℝ) / w ^ 21 := by
    rw [show shape = reserveCycleShapes R.cycles from rfl,
      reserveCycleShapes_card R.cycles history (fun k => (R.placed_trade history k).1)]
    exact palette_reserve_length_le _ q hw₀ hSum (R.quota history)
  rw [Nat.cast_sum] at hCard
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ hw₀.le
  rw [← sum_div, ← sum_mul, ← mul_sum, ZMod.card, Nat.cast_add, Nat.cast_one]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hCard (by norm_num)) (by positivity)) hnR.le

end PaletteReserveList

end HarmoniousTrees.Compact
