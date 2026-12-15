module

public import HarmoniousTrees.Compact.PalettePreliminaryStage

@[expose] public section

/-! The flat-quota alternative for every sufficiently large finite tree. -/

namespace HarmoniousTrees.Compact

open Filter Finset ActiveMass

set_option maxRecDepth 5000 in
set_option maxHeartbeats 750000 in
theorem flat_quota_completion : FlatQuotaCompletion := by
  classical
  let D := paletteDimension
  have hD : 0 < D := by norm_num [D,paletteDimension]
  obtain ⟨K,hPath⟩ := eventually_palette_path_budget (paletteIncidenceConstant D)
    (paletteIncidenceConstant_nonneg D)
  let threshold := max K (max (64 * D) (4 * (1152 * D + 16)))
  refine ⟨threshold, ?_⟩
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (4160 : ℕ), eventually_ge_atTop (D + 1 + D + 1),
    (tendsto_atTop.mp tendsto_palette_scale) 324,
    (tendsto_atTop.mp tendsto_palette_scale) (Real.exp 1),
    (tendsto_atTop.mp tendsto_palette_scale) (8 * (8 * (D : ℝ) + 12)),
    eventually_palette_increment_budget, eventually_palette_catalogue_factor, hPath] with
      n hn hnD hw hExp hLarge hRej hCost hBudget T hT hSparse hFlat
  obtain ⟨j,hj,hQuota⟩ := hFlat
  obtain ⟨hk,hj',hBig⟩ := (show K ≤ j ∧ 64 * D ≤ j ∧ 4 * (1152 * D + 16) ≤ j by
    simpa only [threshold,max_le_iff] using hj)
  have hn₂ : 2 ≤ n := by omega
  letI : NeZero n := ⟨by omega⟩
  have hLog : 1 ≤ Real.log (scale n) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hExp
  have hFail : D + 1 + D < n ^ 2 :=
    lt_of_lt_of_le (show D + 1 + D < n by omega) (by nlinarith)
  have hr : 2 ≤ paletteRadix n := by
    have hOne : 1 ≤ ⌊scale n⌋₊ := Nat.le_floor (show (↑(1 : ℕ) : ℝ) ≤ scale n by
      push_cast
      linarith only [hw])
    unfold paletteRadix
    omega
  have hR : (paletteRadix n : ℝ) ≤ 2 * scale n :=
    (palette_radix_bound n).trans (by linarith only [hw])
  exact rainbow_of_palette_parameters T hT hn hw hLog (palette_log_ratio hn₂) hSparse hD
    (hj'.trans (Nat.le_succ _)) (hBig.trans (Nat.le_succ _)) hQuota hFail hr hR
    (palette_radix_power n) hRej hLarge hCost (hBudget (j+1) (hk.trans (Nat.le_succ _)))

end HarmoniousTrees.Compact
