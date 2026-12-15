module

public import HarmoniousTrees.Compact.PaletteReserveTail
public import HarmoniousTrees.Compact.PaletteLeafSites

@[expose] public section

/-! Simultaneous incidence tests for both sites of each exposed inactive leaf. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact TradePlacement

variable {I : Type*} [Fintype I] [Nonempty I] {n D r : ℕ} [NeZero n]

noncomputable def paletteLeafBound (n r k : ℕ) (w B M : ℝ) : ℝ :=
  w * (2 * (k : ℝ) * (r + 1) / n) + 4 * Real.log (n : ℝ) * (M * B) / Real.log w

theorem palette_single_visit_le (shift : I → ZMod n) (hShift : Function.Injective shift)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) {M B : ℝ} (hM : 0 ≤ M) (hWeight : ∀ i, μ i ≤ M)
    (hOcc : ∀ j : Fin D, ∀ h x, (((univ : Finset I).image shift ∩
      paletteDifferenceProbe r ((r ^ j.val : ℕ) : ZMod n) h x).card : ℝ) ≤ B)
    (side : Bool) (j : Fin D) (x a z : ZMod n) :
    weightedShiftVisits {a} μ (translatedSegmentProbe (paletteSegmentAt n r j x)
      (paletteProbeShift shift side)) z ≤ M * B := by
  classical
  refine (weightedShiftVisits_segment_le r x ((r ^ j.val : ℕ) : ZMod n)
    {a} z _ (paletteProbeShift_injective shift hShift side) μ hM hμ hWeight [(a,0)] ?_ ?_
    (fun p _ => palette_shift_probe_bound shift hOcc side j p.2 _ _)).trans_eq (by simp)
  · intro y hy
    rw [mem_singleton] at hy
    refine ⟨(a,0), by simp, ?_⟩
    exact mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp [hy]⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst p
    exact palette_safe_zero j

set_option maxHeartbeats 650000 in
theorem exists_palette_leaf_history (shift : I → ZMod n) (hShift : Function.Injective shift)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hTotal : ∑ i, μ i = 1)
    {M B w : ℝ} (hM : 0 < M) (hB : 0 < B) (hWeight : ∀ i, μ i ≤ M)
    (hOcc : ∀ j : Fin D, ∀ h x, (((univ : Finset I).image shift ∩
      paletteDifferenceProbe r ((r ^ j.val : ℕ) : ZMod n) h x).card : ℝ) ≤ B)
    (hw : 0 < w) (hLog : 1 ≤ Real.log w) (hn : 2 * D < n ^ 2)
    (offset : ℕ → Bool → ZMod n) (k : ℕ) (next : ∀ j, (Fin j → ZMod n) → FiniteLaw (ZMod n))
    (hDom : ∀ j history f, (∀ x, 0 ≤ f x) →
      (next j history).expect f ≤ 2 * (FiniteLaw.uniform (ZMod n)).expect f) :
    ∃ hist : Fin k → ZMod n, supportedHistory next k hist ∧
      ∀ side (j : Fin D) x,
        weightedSiteProbe μ (translatedSegmentProbe (paletteSegmentAt n r j x) (paletteProbeShift shift side))
          (reserveSites (fun _ => ∅) (fun t s => {offset t s}) k hist side) ≤
        paletteLeafBound n r k w B M := by
  classical
  let probe (c : PaletteSegmentTest n D) :=
    translatedSegmentProbe (paletteSegmentAt n r c.2.1 c.2.2) (paletteProbeShift shift c.1)
  let shape (t : ℕ) (side : Bool) := ({offset t side} : Finset (ZMod n))
  let inc (c : PaletteSegmentTest n D) (t : ℕ) (_ : Fin t → ZMod n) :=
    weightedShiftVisits (shape t c.1) μ (probe c)
  let mean := 2 * ((r : ℝ) + 1) / n
  have hn₀ := Nat.pos_of_ne_zero (NeZero.ne n)
  have hFail : (∑ _ : PaletteSegmentTest n D, Real.exp (-(4 * Real.log (n : ℝ)))) < 1 := by
    refine (palette_probe_failure_bound hn₀ palette_segment_test_card).trans_lt ?_
    exact (div_lt_one (by positivity : 0 < (n : ℝ) ^ 2)).mpr (by exact_mod_cast hn)
  have hRange (c t h z) : 0 ≤ inc c t h z ∧ inc c t h z ≤ M * B :=
    ⟨sum_nonneg (fun i _ => mul_nonneg (hμ i) (Nat.cast_nonneg _)),
      palette_single_visit_le shift hShift μ hμ hM.le hWeight hOcc c.1 c.2.1 c.2.2 (offset t c.1) z⟩
  have hMean (c t h) : (next t h).expect (inc c t h) ≤ mean := by
    refine (weightedShiftVisits_mean_le (shape t c.1) μ (probe c) hμ hTotal (r+1)
      (fun i => (translatedSegmentProbe_card _ _ i).le.trans (shiftSegment_card_le _ _ _))
      (next t h) (hDom t h)).trans_eq ?_
    simp [shape, ZMod.card, mean]
  obtain ⟨hist,hs,hBound⟩ := exists_history_palette_bounds_varying next inc (fun _ _ => mean)
    (fun _ => M * B) (fun _ => mul_pos hM hB) hw hLog hRange hMean
    (fun _ _ => by unfold mean; positivity) k (fun _ => 4 * Real.log n) hFail
  refine ⟨hist,hs,fun side j x => ?_⟩
  have h := reserveSites_probe_le_history (fun _ => ∅) shape side μ hμ (probe (side,j,x)) k hist
  rw [show weightedSiteProbe μ (probe (side,j,x)) ∅ = 0 by simp [weightedSiteProbe],zero_add] at h
  refine (h.trans (hBound (side,j,x)).le).trans_eq ?_
  simp only [paletteLeafBound, sum_const, card_range, nsmul_eq_mul, mean]
  ring

end HarmoniousTrees.Compact
