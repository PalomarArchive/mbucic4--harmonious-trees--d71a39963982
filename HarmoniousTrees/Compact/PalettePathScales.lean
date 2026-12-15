module

public import HarmoniousTrees.Compact.PaletteScales

@[expose] public section

/-! Absorb the fixed path constants into the palette's load budgets. -/

namespace HarmoniousTrees.Compact

theorem palette_raw_survival_budget {C p w D : ℝ} (hp : 1 ≤ p) (hw : 1 ≤ w)
    (hLargeP : 16 * (2 + 4 * D) * C ≤ p) (hLargeW : 16 * (2 + 4 * D) * C ≤ w) :
    (2 + 4 * D) * (2 * (C * (1 / p + 1 / w ^ 16))) ≤ 1 / 4 := by
  have hP : (2 + 4 * D) * C / p ≤ 1 / 16 := by
    apply (div_le_iff₀ (by linarith : 0 < p)).mpr
    linarith
  have hW : (2 + 4 * D) * C / w ^ 16 ≤ 1 / 16 := by
    apply (div_le_iff₀ (pow_pos (by linarith : 0 < w) 16)).mpr
    have hwP : w ≤ w ^ (16 : ℕ) := (pow_one w).symm.le.trans
      (pow_le_pow_right₀ hw (show 1 ≤ 16 by decide))
    linarith
  calc
    _ = 2 * ((2 + 4 * D) * C / p + (2 + 4 * D) * C / w ^ 16) := by ring
    _ ≤ _ := by linarith

theorem palette_reverse_source_ratio {n m w : ℝ} (hn : 0 < n) (hw : 2 ≤ w)
    (hSparse : m ≤ n / w ^ 20) : m / (n - m) ≤ 2 / w ^ 20 := by
  have hW : 0 < w ^ 20 := pow_pos (by linarith : 0 < w) _
  have hPow : 2 ≤ w ^ 20 := calc
    _ ≤ w := hw
    _ = w ^ (1 : ℕ) := (pow_one w).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith : 1 ≤ w) (by decide : 1 ≤ 20)
  have hHalf : m ≤ n / 2 := hSparse.trans (div_le_div_of_nonneg_left hn.le (by norm_num) hPow)
  have hDiff : 0 < n - m := by linarith
  calc
    _ ≤ (n / w ^ 20) / (n - m) := div_le_div_of_nonneg_right hSparse hDiff.le
    _ ≤ (n / w ^ 20) / (n / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ = _ := by field_simp [hn.ne', hW.ne']

theorem palette_weighted_join_budget {n m w r C C' p : ℝ} (hn : 0 < n) (hw : 2 ≤ w)
    (hr : 0 ≤ r) (hR : r + 1 ≤ 3 * w) (hSparse : m ≤ n / w ^ 20)
    (hC : 0 ≤ C) (hC' : 0 ≤ C') (hp : 1 ≤ p)
    (hLargeP : 48 * C * C' ≤ p) (hLargeW : 48 * C * (C' + 6) ≤ w) :
    4 * C * (C' * (1 / p + 1 / w ^ 16) + m / (n - m) * (r + 1)) ≤ 1 / 4 := by
  have hw₀ : 0 < w := by linarith
  have hw₁ : 1 ≤ w := by linarith
  have h₁ : (C * C') / p ≤ 1 / 48 := by
    apply (div_le_iff₀ (by linarith : 0 < p)).mpr
    linarith
  have h₂ : (C * C') / w ^ 16 ≤ 1 / 48 := by
    apply (div_le_iff₀ (pow_pos hw₀ _)).mpr
    have hW : w ≤ w ^ 16 := (pow_one w).symm.le.trans (pow_le_pow_right₀ hw₁ (by decide))
    nlinarith
  have h₃ : C * (m / (n - m) * (r + 1)) ≤ 1 / 48 := by
    have h := palette_reverse_source_ratio hn hw hSparse
    have hReverse : m / (n - m) * (r + 1) ≤ 6 / w ^ 19 := calc
      _ ≤ (2 / w ^ 20) * (r + 1) := mul_le_mul_of_nonneg_right h (by linarith)
      _ ≤ (2 / w ^ 20) * (3 * w) := mul_le_mul_of_nonneg_left hR (by positivity)
      _ = _ := by
        rw [show w ^ 20 = w ^ 19 * w by rw [show 20 = 19 + 1 by decide, pow_add, pow_one]]
        field_simp [hw₀.ne']
        norm_num
    refine (mul_le_mul_of_nonneg_left hReverse hC).trans ?_
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (pow_pos hw₀ _)).mpr
    have hW : w ≤ w ^ 19 := (pow_one w).symm.le.trans (pow_le_pow_right₀ hw₁ (by decide))
    nlinarith [mul_nonneg hC hC']
  calc
    _ = 4 * ((C * C') / p + (C * C') / w ^ 16 + C * (m / (n - m) * (r + 1))) := by ring
    _ ≤ _ := by linarith

end HarmoniousTrees.Compact
