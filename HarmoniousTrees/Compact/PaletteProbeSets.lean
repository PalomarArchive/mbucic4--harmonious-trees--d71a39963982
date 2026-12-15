module

public import HarmoniousTrees.Compact.PaletteCoreLabel
public import HarmoniousTrees.Compact.PaletteScales
public import HarmoniousTrees.Compact.MissingFibre
public import HarmoniousTrees.Compact.Segments

@[expose] public section

/-! Simultaneous tests for segment differences and attainable missing-colour classes. -/

namespace HarmoniousTrees.Compact

open Finset TradePlacement

variable {n D : ℕ} [NeZero n]

abbrev PaletteProbe (n D : ℕ) := (Fin D × ZMod n × ZMod n) ⊕ ZMod n

def paletteDifferenceProbe (r : ℕ) (step h x : ZMod n) : Finset (ZMod n) :=
  badShifts (shiftSegment r 0 h) (shiftSegment r x step)

theorem shiftSegment_card_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (r : ℕ) (x step : G) : (shiftSegment r x step).card ≤ r + 1 :=
  card_image_le.trans_eq (card_range _)

theorem paletteDifferenceProbe_card_le (r : ℕ) (step h x : ZMod n) :
    (paletteDifferenceProbe r step h x).card ≤ (r + 1) ^ 2 := by
  refine (card_badShifts_le _ _).trans ?_
  rw [pow_two]
  exact Nat.mul_le_mul (shiftSegment_card_le r _ _) (shiftSegment_card_le r _ _)

theorem badShifts_shiftSegment (r : ℕ) (d h x y : ZMod n) :
    badShifts (shiftSegment r x h) (shiftSegment r y d) = paletteDifferenceProbe r d h (y - x) := by
  ext a
  simp only [paletteDifferenceProbe, badShifts, mem_image]
  constructor
  · rintro ⟨⟨v, u⟩, hm, rfl⟩
    obtain ⟨hv, hu⟩ := mem_product.mp hm
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    refine ⟨((y - x) + j • d, 0 + i • h),
      mem_product.mpr ⟨mem_image.mpr ⟨j, hj, rfl⟩, mem_image.mpr ⟨i, hi, rfl⟩⟩, ?_⟩
    dsimp only
    abel
  · rintro ⟨⟨v, u⟩, hm, rfl⟩
    obtain ⟨hv, hu⟩ := mem_product.mp hm
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    refine ⟨(y + j • d, x + i • h),
      mem_product.mpr ⟨mem_image.mpr ⟨j, hj, rfl⟩, mem_image.mpr ⟨i, hi, rfl⟩⟩, ?_⟩
    dsimp only
    abel

theorem paletteDifferenceProbe_zero (r : ℕ) (d x : ZMod n) :
    paletteDifferenceProbe r d 0 x = shiftSegment r x d := by
  have hZero : shiftSegment r (0 : ZMod n) 0 = {0} := by
    ext a
    simp only [shiftSegment, mem_image, nsmul_zero, add_zero, mem_singleton]
    exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨0, mem_range.mpr (Nat.zero_lt_succ _), h.symm⟩⟩
  ext a
  simp only [paletteDifferenceProbe, hZero, badShifts, mem_image]
  constructor
  · rintro ⟨⟨v, u⟩, h, rfl⟩
    obtain ⟨hv, hu⟩ := mem_product.mp h
    rwa [mem_singleton.mp hu, sub_zero]
  · intro ha
    exact ⟨(a, 0), mem_product.mpr ⟨ha, mem_singleton_self _⟩, sub_zero _⟩

theorem paletteDifferenceProbe_negate (r : ℕ) (d h x : ZMod n) :
    (paletteDifferenceProbe r d h x).image (fun a => -a) =
      paletteDifferenceProbe r d h (-x - r • d + r • h) := by
  have hNeg (a b : ZMod n) : -(a - b) = -a - -b := by abel
  have hImage (a t : ZMod n) : (shiftSegment r a t).image (fun v => -v) =
      shiftSegment r (-a - r • t) t := by
    rw [← shiftSegment_neg]
    rw [shiftSegment, shiftSegment, image_image]
    exact image_congr (fun j _ => by simp [add_comm])
  have hShifts (u v : Finset (ZMod n)) : (badShifts u v).image (fun a => -a) =
      badShifts (u.image (fun a => -a)) (v.image (fun a => -a)) := by
    ext a
    simp only [badShifts, mem_image]
    constructor
    · rintro ⟨_, ⟨⟨q, p⟩, h, rfl⟩, rfl⟩
      obtain ⟨hq, hp⟩ := mem_product.mp h
      exact ⟨(-q, -p), mem_product.mpr ⟨mem_image.mpr ⟨q, hq, rfl⟩, mem_image.mpr ⟨p, hp, rfl⟩⟩, (hNeg q p).symm⟩
    · rintro ⟨⟨q, p⟩, h, rfl⟩
      obtain ⟨h1,h2⟩ := mem_product.mp h
      obtain ⟨q, hq, rfl⟩ := mem_image.mp h1
      obtain ⟨p, hp, rfl⟩ := mem_image.mp h2
      exact ⟨q - p, ⟨(q, p), mem_product.mpr ⟨hq, hp⟩, rfl⟩, hNeg q p⟩
  change (badShifts (shiftSegment r 0 h) (shiftSegment r x d)).image (fun a => -a) = _
  rw [hShifts, hImage, hImage, badShifts_shiftSegment]
  congr 1
  abel

noncomputable def paletteProbeSet (r : ℕ) (step : Fin D → ZMod n) (slope : ZMod n) :
    PaletteProbe n D → Finset (ZMod n)
  | .inl (j, h, x) => paletteDifferenceProbe r (step j) h x
  | .inr c => affineValues slope c

theorem paletteProbe_count_le : Fintype.card (PaletteProbe n D) ≤ (D + 1) * n ^ 2 := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  simp only [PaletteProbe, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card, Nat.add_mul, one_mul]
  have hN : n ≤ n ^ 2 := by nlinarith
  rw [← pow_two]
  exact Nat.add_le_add_left hN _

theorem paletteProbe_failure_sum_lt_one (h : D + 1 < n ^ 2) :
    (∑ _ : PaletteProbe n D, Real.exp (-(4 * Real.log (n : ℝ)))) < 1 := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  refine (palette_probe_failure_bound hn (paletteProbe_count_le (D := D) (n := n))).trans_lt ?_
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  exact (div_lt_one (pow_pos hn' _)).mpr (by exact_mod_cast h)

end HarmoniousTrees.Compact
