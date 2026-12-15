module

public import HarmoniousTrees.Compact.QuotaBound
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! The compact manuscript's actual radix and asymptotic palette scales. -/

namespace HarmoniousTrees.Compact

open Filter Asymptotics
open scoped Topology

set_option maxRecDepth 8192

@[irreducible] def paletteDimension : ℕ := 100000000000

noncomputable def paletteRadix (n : ℕ) : ℕ := ⌊scale n⌋₊ + 1

theorem palette_scale_pow (n : ℕ) : scale n ^ paletteDimension = n := by
  have hExponent : (denseExponent / 100) * (paletteDimension : ℝ) = 1 := by
    norm_num [denseExponent, paletteDimension]
  rw [scale, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), hExponent, Real.rpow_one]

theorem palette_radix_bound (n : ℕ) : (paletteRadix n : ℝ) ≤ scale n + 1 := by
  unfold paletteRadix
  push_cast
  exact add_le_add (Nat.floor_le (show 0 ≤ scale n by unfold scale; positivity)) le_rfl

theorem palette_radix_power (n : ℕ) : n < paletteRadix n ^ paletteDimension := by
  have hRadix : scale n < (paletteRadix n : ℝ) := by
    simpa only [paletteRadix, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (scale n)
  have hNe : paletteDimension ≠ 0 := by norm_num [paletteDimension]
  have hScale : 0 ≤ scale n := by unfold scale; positivity
  have hCompare (k : ℕ) (hk : k ≠ 0) : (scale n) ^ k < (paletteRadix n : ℝ) ^ k :=
    pow_lt_pow_left₀ hRadix hScale hk
  have h := hCompare paletteDimension hNe
  rw [palette_scale_pow] at h
  exact_mod_cast h

theorem tendsto_palette_scale : Tendsto scale atTop atTop := by
  have hExponent : 0 < denseExponent / 100 := by unfold denseExponent; positivity
  exact (tendsto_rpow_atTop hExponent).comp tendsto_natCast_atTop_atTop

theorem eventually_palette_log_bound : ∀ᶠ n : ℕ in atTop, Real.log (8 * (n : ℝ)) ≤ scale n := by
  have hExponent : 0 < denseExponent / 100 := by unfold denseExponent; positivity
  have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ) / scale n) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hExponent).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hHalf : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) / scale n ≤ 1 / 2 :=
    (hLog.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hLarge : ∀ᶠ n : ℕ in atTop, 2 * Real.log 8 ≤ scale n :=
    (tendsto_atTop.mp tendsto_palette_scale) _
  filter_upwards [hHalf, hLarge, eventually_ge_atTop (1 : ℕ)] with n h₁ h₂ hn
  have hPos := scale_pos (zero_lt_one.trans_le hn)
  rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) (by exact_mod_cast (show n ≠ 0 by omega))]
  have hLn := (div_le_iff₀ hPos).mp h₁
  linarith

theorem eventually_palette_walk_length : ∀ᶠ n : ℕ in atTop,
    ((2 + 4 * paletteDimension * (paletteRadix n - 1) : ℕ) : ℝ) ≤ scale n ^ 2 := by
  have hLarge : ∀ᶠ n : ℕ in atTop, (4 * (paletteDimension : ℝ) + 2) ≤ scale n :=
    (tendsto_atTop.mp tendsto_palette_scale) _
  filter_upwards [hLarge] with n hn
  have hRadix : ((paletteRadix n - 1 : ℕ) : ℝ) ≤ scale n := by
    rw [paletteRadix, Nat.add_sub_cancel]
    exact Nat.floor_le (by unfold scale; positivity)
  have hDim : 0 ≤ (paletteDimension : ℝ) := Nat.cast_nonneg _
  push_cast
  calc
    _ ≤ 2 + 4 * (paletteDimension : ℝ) * scale n := by gcongr
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ scale n by linarith)]

theorem palette_log_ratio {n : ℕ} (hn : 2 ≤ n) :
    Real.log (n : ℝ) / Real.log (scale n) = paletteDimension := by
  have h := congrArg Real.log (palette_scale_pow n)
  rw [Real.log_pow] at h
  have hpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hne : Real.log (scale n) ≠ 0 := by
    intro he
    rw [he, mul_zero] at h
    exact hpos.ne' h.symm
  exact (div_eq_iff hne).mpr h.symm

theorem palette_probe_failure_bound {Q : Type*} [Fintype Q] {n D : ℕ}
    (hn : 0 < n) (hCount : Fintype.card Q ≤ D * n ^ 2) :
    (∑ _p : Q, Real.exp (-(4 * Real.log (n : ℝ)))) ≤ (D : ℝ) / (n : ℝ) ^ 2 := by
  have hPos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLog : Real.log ((n : ℝ) ^ 4) = 4 * Real.log (n : ℝ) := by
    rw [Real.log_pow]
    norm_num
  have hExp : Real.exp (-(4 * Real.log (n : ℝ))) = 1 / (n : ℝ) ^ 4 := by
    rw [Real.exp_neg, ← hLog, Real.exp_log (pow_pos hPos _), one_div]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hExp, mul_one_div]
  apply (div_le_iff₀ (pow_pos hPos 4)).mpr
  calc
    _ ≤ (D : ℝ) * (n : ℝ) ^ 2 := by exact_mod_cast hCount
    _ = _ := by field_simp [hPos.ne']

theorem eventually_palette_increment_budget : ∀ᶠ n : ℕ in atTop,
    8 * (paletteDimension * (paletteRadix n * (2 * paletteRadix n + 1) * paletteRadix n)) ≤ n := by
  filter_upwards [(tendsto_atTop.mp tendsto_palette_scale) (160 * (paletteDimension : ℝ))] with n hW
  let w := scale n
  let r : ℝ := paletteRadix n
  have hD : 4 ≤ paletteDimension := by norm_num [paletteDimension]
  have hD' : (4 : ℝ) ≤ paletteDimension := by exact_mod_cast hD
  have hw : 1 ≤ w := by dsimp only [w]; linarith
  have hr : r ≤ 2 * w := (palette_radix_bound n).trans (by dsimp only [w]; linarith)
  have hr₀ : 0 ≤ r := Nat.cast_nonneg _
  have hPower : (160 * (paletteDimension : ℝ)) ≤ w ^ (paletteDimension - 3) :=
    hW.trans ((pow_one w).symm.le.trans (pow_le_pow_right₀ hw (show 1 ≤ paletteDimension - 3 by omega)))
  have hTarget : 8 * ((paletteDimension : ℝ) * (r * (2 * r + 1) * r)) ≤ n := calc
    _ ≤ 8 * ((paletteDimension : ℝ) * ((2 * w) * (5 * w) * (2 * w))) := by
      have h : 2 * r + 1 ≤ 5 * w := by linarith
      gcongr
    _ = (160 * (paletteDimension : ℝ)) * w ^ 3 := by ring
    _ ≤ w ^ (paletteDimension - 3) * w ^ 3 := mul_le_mul_of_nonneg_right hPower (by positivity)
    _ = n := by rw [← pow_add, Nat.sub_add_cancel (by omega), palette_scale_pow]
  dsimp only [r] at hTarget
  exact_mod_cast hTarget

theorem eventually_palette_catalogue_cost (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ n : ℕ in atTop, ∀ H ≤ n,
      K * (paletteRadix n : ℝ) * ((Nat.log 2 H : ℝ) + 2) ≤ scale n ^ 2 / 64 := by
  let A := 256 * (K + 1)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hExponent : 0 < denseExponent / 100 := by unfold denseExponent; positivity
  have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ) / scale n) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hExponent).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hSmall := hLog.eventually (eventually_le_nhds (div_pos hlog2 hA))
  have hLarge : ∀ᶠ n : ℕ in atTop, max 1 (2 * A) ≤ scale n :=
    (tendsto_atTop.mp tendsto_palette_scale) _
  filter_upwards [hSmall, hLarge, eventually_ge_atTop (1 : ℕ)] with n hSmall hw hn H hH
  let w := scale n
  have hw₁ : 1 ≤ w := (le_max_left _ _).trans hw
  have hw₀ : 0 < w := zero_lt_one.trans_le hw₁
  have hWlarge : 2 * A ≤ w := (le_max_right _ _).trans hw
  have hRadix : (paletteRadix n : ℝ) ≤ 2 * w := (palette_radix_bound n).trans (by linarith)
  have hLog2 : (Nat.log 2 H : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show 2 ^ Nat.log 2 H ≤ n from by
      by_cases h : H = 0
      · simpa [h] using hn
      · exact (Nat.pow_log_le_self 2 h).trans hH)
  have hLogN : Real.log (n : ℝ) ≤ Real.log 2 / A * w := (div_le_iff₀ hw₀).mp hSmall
  have hDim : (Nat.log 2 H : ℝ) ≤ w / A := by
    apply (le_div_iff₀ hA).mpr
    have he : Real.log 2 / A * w = w / A * Real.log 2 := by ring
    rw [he] at hLogN
    have h := (mul_le_mul_iff_left₀ hlog2).mp (by
      simpa only [mul_comm (Real.log 2)] using hLog2.trans hLogN)
    exact (le_div_iff₀ hA).mp h
  have hTwo : (2 : ℝ) ≤ w / A := (le_div_iff₀ hA).mpr hWlarge
  have hConst : 4 * K / A ≤ 1 / 64 := by
    apply (div_le_iff₀ hA).mpr
    dsimp only [A]
    linarith
  calc
    _ ≤ K * (2 * w) * (2 * (w / A)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hRadix hK) _ (by positivity) (by positivity)
      linarith
    _ = (4 * K / A) * w ^ 2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hConst (sq_nonneg w)).trans_eq (by ring)

end HarmoniousTrees.Compact
