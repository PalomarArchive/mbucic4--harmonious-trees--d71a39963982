module

public import HarmoniousTrees.Compact.PaletteProbeScales
public import HarmoniousTrees.Compact.PaletteLeafTail

@[expose] public section

/-! One constant controls the sum of all four incidence costs in each direction. -/

namespace HarmoniousTrees.Compact

noncomputable def paletteIncidenceConstant (D : ℕ) : ℝ :=
  120 + paletteTailCoefficient D (paletteProbeCap D)

theorem paletteIncidenceConstant_nonneg (D : ℕ) : 0 ≤ paletteIncidenceConstant D :=
  add_nonneg (by norm_num) (paletteTailCoefficient_nonneg _ _)

set_option maxHeartbeats 650000 in
theorem palette_all_incidence_costs {n D I b r p : ℕ} {w : ℝ}
    (hn : 0 < n) (hw : 1 ≤ w) (hLog : Real.log (n : ℝ) / Real.log w = D)
    (hr : (r : ℝ) ≤ 2 * w) (hSparse : (I : ℝ) ≤ n / w ^ 100)
    (hSites : (b : ℝ) ≤ 2 * (n : ℝ) / w ^ 36) :
    let B := paletteProbeCap D
    let M := 16 / (p : ℝ)
    paletteCoreSegmentBound n I r B w M + 3 * (M * ((B : ℝ) + 1)) +
      paletteLeafBound n r b w ((B : ℝ) + 1) M + paletteReserveBound n D r w ((B : ℝ) + 1) M ≤
      paletteIncidenceConstant D * (1 / (p : ℝ) + 1 / w ^ 16) := by
  intro B M
  have hw₀ : 0 < w := zero_lt_one.trans_le hw
  have hMean := palette_mean_scale (Nat.cast_pos.mpr hn : 0 < (n : ℝ)) hw (Nat.cast_nonneg r) hr
    (Nat.cast_nonneg I) (Nat.cast_nonneg b) hSparse hSites
  have hLogTerm (y : ℝ) : 4 * Real.log (n : ℝ) * y / Real.log w = 4 * (D : ℝ) * y := by
    rw [← hLog]
    ring
  have hTail : 4 * (D : ℝ) * (328 * B * M) + 3 * (M * ((B : ℝ) + 1)) +
      4 * D * (M * ((B : ℝ) + 1)) + 4 * D * ((8 * (D : ℝ) + 8) * M * ((B : ℝ) + 1)) =
      paletteTailCoefficient D B * (1 / (p : ℝ)) := by
    unfold M paletteTailCoefficient
    ring
  have hMix : 120 * (1 / w ^ 16) + paletteTailCoefficient D B * (1 / (p : ℝ)) ≤
      paletteIncidenceConstant D * (1 / (p : ℝ) + 1 / w ^ 16) := by
    change _ ≤ (120 + paletteTailCoefficient D B) * _
    have hPos := paletteTailCoefficient_nonneg D B
    have hOne : 0 ≤ 120 * (1 / (p : ℝ)) := by positivity
    have hTwo : 0 ≤ paletteTailCoefficient D B * (1 / w ^ 16) := by positivity
    linarith only [hOne,hTwo]
  unfold paletteCoreSegmentBound paletteLeafBound paletteReserveBound
  rw [hLogTerm, hLogTerm, hLogTerm]
  apply le_trans _ hMix
  rw [← hTail]
  linarith only [hMean]

end HarmoniousTrees.Compact
