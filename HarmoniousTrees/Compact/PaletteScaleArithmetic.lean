module

public import HarmoniousTrees.Compact.PaletteScales

@[expose] public section

/-! Numerical margins for the compact palette's tapered transfers and corrections. -/

namespace HarmoniousTrees.Compact

set_option maxRecDepth 8192

theorem palette_taper_bound {w n m R : ℝ} (hw : 1 ≤ w) (hn : 0 < n) (hm : 0 ≤ m)
    (hSparse : m ≤ n / w ^ 20) (_hR₀ : 0 ≤ R) (hR₁ : R ≤ w ^ 5 + 1) :
    (2 * R + 1) * (3 * m + 2 * m * w ^ 2) / n ≤ 25 / w ^ 13 := by
  have hwPos : 0 < w := zero_lt_one.trans_le hw
  have hw₂ : 1 ≤ w ^ 2 := one_le_pow₀ hw
  have hw₅ : 1 ≤ w ^ 5 := one_le_pow₀ hw
  have hPart₁ : 2 * R + 1 ≤ 5 * w ^ 5 := by linarith
  have hPart₂ : 3 * m + 2 * m * w ^ 2 ≤ 5 * m * w ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hw₂ hm]
  have hProd : (2 * R + 1) * (3 * m + 2 * m * w ^ 2) ≤ (5 * w ^ 5) * (5 * m * w ^ 2) := by
    exact mul_le_mul hPart₁ hPart₂ (by positivity) (by positivity)
  apply (div_le_iff₀ hn).mpr
  calc
    _ ≤ _ := hProd
    _ = 25 * w ^ 7 * m := by ring
    _ ≤ 25 * w ^ 7 * (n / w ^ 20) := mul_le_mul_of_nonneg_left hSparse (by positivity)
    _ = (25 / w ^ 13) * n := by
      rw [show w ^ 20 = w ^ 7 * w ^ 13 from pow_add w 7 13]
      field_simp [hwPos.ne']

theorem palette_taper_reserve {w mass : ℝ} (hw : 64 ≤ w) (hMass : mass ≤ 1 - 1 / (32 * w)) :
    1 / (40 * w) ≤ 1 - (1 + (50 / w ^ 13)) * mass := by
  have hwPos : 0 < w := by linarith
  have hwOne : 1 ≤ w := by linarith
  have hPow : 8000 ≤ w ^ 12 := calc
    _ ≤ (64 : ℝ) ^ (3 : ℕ) := by norm_num
    _ ≤ w ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hw _
    _ ≤ _ := pow_le_pow_right₀ hwOne (by decide : 3 ≤ 12)
  have hEta : 50 / w ^ 13 ≤ 1 / (160 * w) := by
    apply (div_le_div_iff₀ (pow_pos hwPos 13) (by positivity : 0 < 160 * w)).mpr
    rw [one_mul, show w ^ 13 = w ^ 12 * w from pow_succ w 12]
    have h := mul_le_mul_of_nonneg_right hPow hwPos.le
    linarith
  have hMass₁ : mass ≤ 1 := hMass.trans (sub_le_self _ (by positivity))
  have hUpper := mul_le_mul_of_nonneg_left hMass₁ (show 0 ≤ 50 / w ^ 13 by positivity)
  calc
    _ = 1 / (32 * w) - 1 / (160 * w) := by field_simp [hwPos.ne']; ring
    _ ≤ _ := by linarith

theorem palette_correction_scales {w n m R : ℝ} (hw : 64 ≤ w) (hn : 0 < n) (hm : 0 ≤ m)
    (hSparse : m ≤ n / w ^ 20) (hR : w ^ 5 ≤ R) :
    let err := m / (n - 2 * m)
    let J := 2 / R
    0 < n - 2 * m ∧ (J * w ^ 2 < 1) ∧
    (1 / (64 * w) + (err + J) * w ^ 2 ≤ 1 / (40 * w)) ∧
    ((m / n) * w ^ 2 + (err + J) * w ^ 2 ≤ 1 / w ^ 2) := by
  have hwPos : 0 < w := by linarith
  have hwOne : 1 ≤ w := by linarith
  have hRpos : 0 < R := (pow_pos hwPos 5).trans_le hR
  have hPowFour : (4 : ℝ) ≤ w ^ 20 := calc
    _ ≤ w := by linarith
    _ = w ^ (1 : ℕ) := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ hwOne (by decide : 1 ≤ 20)
  have hMfour : m ≤ n / 4 := hSparse.trans (div_le_div_of_nonneg_left hn.le (by norm_num) hPowFour)
  have hDpos : 0 < n - 2 * m := by linarith
  have hRatio : m / n ≤ 1 / w ^ 20 := by
    apply (div_le_iff₀ hn).mpr
    exact hSparse.trans_eq (by ring)
  have hErr : m / (n - 2 * m) ≤ 1 / w ^ 5 := by
    calc
      _ ≤ m / (n / 2) := div_le_div_of_nonneg_left hm (by positivity) (by linarith)
      _ = 2 * (m / n) := by ring
      _ ≤ 2 * (1 / w ^ 20) := mul_le_mul_of_nonneg_left hRatio (by norm_num)
      _ ≤ _ := by
        have h₁ : (2 : ℝ) ≤ w ^ 15 := calc
          _ ≤ w := by linarith
          _ = w ^ (1 : ℕ) := (pow_one _).symm
          _ ≤ _ := pow_le_pow_right₀ hwOne (by decide : 1 ≤ 15)
        rw [mul_one_div]
        apply (div_le_div_iff₀ (pow_pos hwPos 20) (pow_pos hwPos 5)).mpr
        rw [one_mul, show w ^ 20 = w ^ 15 * w ^ 5 from pow_add w 15 5]
        exact mul_le_mul_of_nonneg_right h₁ (by positivity)
  have hJ : 2 / R ≤ 2 / w ^ 5 := div_le_div_of_nonneg_left (by norm_num) (pow_pos hwPos 5) hR
  have hTogether : (m / (n - 2 * m) + 2 / R) * w ^ 2 ≤ 3 / w ^ 3 := by
    calc
      _ ≤ (1 / w ^ 5 + 2 / w ^ 5) * w ^ 2 := mul_le_mul_of_nonneg_right (add_le_add hErr hJ) (by positivity)
      _ = _ := by
        rw [← add_div, show w ^ 5 = w ^ 3 * w ^ 2 from pow_add w 3 2]
        field_simp [hwPos.ne']
        norm_num
  have hWcube : (3 : ℝ) ≤ w ^ 3 := calc
    _ ≤ w := by linarith
    _ = w ^ (1 : ℕ) := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ hwOne (by decide : 1 ≤ 3)
  have hSmall : 3 / w ^ 3 ≤ 3 / (320 * w) := by
    have hWsq : (320 : ℝ) ≤ w ^ 2 :=
      (by norm_num : (320 : ℝ) ≤ 64 ^ (2 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hw _)
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [show w ^ 3 = w ^ 2 * w from pow_succ w 2]
    exact mul_le_mul_of_nonneg_right hWsq hwPos.le
  dsimp only
  refine ⟨hDpos, ?_, ?_, ?_⟩
  · calc
      _ ≤ (2 / w ^ 5) * w ^ 2 := mul_le_mul_of_nonneg_right hJ (by positivity)
      _ = 2 / w ^ 3 := by rw [show w ^ 5 = w ^ 3 * w ^ 2 from pow_add w 3 2]; field_simp [hwPos.ne']
      _ < 1 := (div_lt_one (pow_pos hwPos 3)).mpr (by linarith)
  · have h := hTogether.trans hSmall
    calc
      _ ≤ 1 / (64 * w) + 3 / (320 * w) := add_le_add le_rfl h
      _ = _ := by field_simp [hwPos.ne']; ring
  · have hMpow : m / n * w ^ 2 ≤ 1 / w ^ 3 := by
      calc
        _ ≤ (1 / w ^ 20) * w ^ 2 := mul_le_mul_of_nonneg_right hRatio (by positivity)
        _ = 1 / w ^ 18 := by rw [show w ^ 20 = w ^ 18 * w ^ 2 from pow_add w 18 2]; field_simp [hwPos.ne']
        _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (pow_pos hwPos 3)
          (pow_le_pow_right₀ hwOne (by decide : 3 ≤ 18))
    calc
      _ ≤ 1 / w ^ 3 + 3 / w ^ 3 := add_le_add hMpow hTogether
      _ = 4 / w ^ 3 := by ring
      _ ≤ _ := by
        apply (div_le_div_iff₀ (pow_pos hwPos 3) (pow_pos hwPos 2)).mpr
        rw [one_mul, show w ^ 3 = w * w ^ 2 from pow_succ' w 2]
        exact mul_le_mul_of_nonneg_right (by linarith : (4 : ℝ) ≤ w) (by positivity)

theorem palette_trade_translation_budget {w n m r s C : ℝ} (hw : 1 ≤ w)
    (hn : 0 ≤ n) (hm : 0 ≤ m) (hC : 0 ≤ C) (hs : 0 ≤ s)
    (hR : r ≤ 2 * w) (hShape : s ≤ C * r) (hDelete : m ≤ n / w ^ 20) (hLarge : 8 * C ≤ w) :
    4 * s * m ≤ n := by
  have hw₀ : 0 < w := zero_lt_one.trans_le hw
  have hFactor : 8 * C ≤ w ^ 19 :=
    hLarge.trans ((pow_one w).symm.le.trans (pow_le_pow_right₀ hw (by decide : 1 ≤ 19)))
  calc
    _ ≤ (4 * s) * (n / w ^ 20) :=
      mul_le_mul_of_nonneg_left hDelete (by positivity)
    _ ≤ (8 * C * w) * (n / w ^ 20) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h := hShape.trans (mul_le_mul_of_nonneg_left hR hC)
      linarith
    _ = (8 * C / w ^ 19) * n := by
      rw [show w ^ 20 = w ^ 19 * w by rw [show 20 = 19 + 1 by decide, pow_add, pow_one]]
      field_simp [hw₀.ne'] <;> ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right ((div_le_one (pow_pos hw₀ _)).mpr hFactor) hn).trans_eq (one_mul _)

end HarmoniousTrees.Compact
