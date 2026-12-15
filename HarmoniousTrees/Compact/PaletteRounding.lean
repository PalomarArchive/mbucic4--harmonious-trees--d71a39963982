module

public import HarmoniousTrees.Discrepancy

@[expose] public section

/-! At the compact palette scales, the checked rounding bound fits the reserved discrepancies. -/

namespace HarmoniousTrees.Compact

set_option maxRecDepth 8192

theorem palette_rounding_length_le {N : ℕ} {w gap : ℝ} (hN : 1 ≤ N)
    (hw : 16 ≤ w) (hGap : (w ^ 6)⁻¹ ≤ gap) (hLog : Real.log N ≤ w) :
    (Discrepancy.roundingLength N gap : ℝ) ≤ w ^ 8 := by
  have hwPos : 0 < w := by linarith
  have hGapPos : 0 < gap := (inv_pos.mpr (pow_pos hwPos 6)).trans_le hGap
  have hInv : gap⁻¹ ≤ w ^ 6 := by
    calc
      _ ≤ ((w ^ 6)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr (pow_pos hwPos 6)) hGap
      _ = _ := inv_inv _
  have hLogNonneg : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hRaw : 10 * gap⁻¹ * Real.log N ≤ 10 * w ^ 7 := by
    rw [pow_succ, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hInv (by norm_num)) hLog hLogNonneg (by positivity)
  have hCeil := Nat.ceil_lt_add_one (a := 10 * gap⁻¹ * Real.log N) (by positivity)
  have hPower : 1 ≤ w ^ 7 := one_le_pow₀ (by linarith)
  have hLarge : 12 * w ^ 7 ≤ w ^ 8 := by
    rw [show w ^ 8 = w * w ^ 7 from pow_succ' w 7]
    exact mul_le_mul_of_nonneg_right (by linarith : (12 : ℝ) ≤ w) (pow_nonneg hwPos.le 7)
  unfold Discrepancy.roundingLength
  push_cast
  linarith

theorem palette_rounding_error_le {w pathLength mass quota logFactor : ℝ}
    (hw : 6 ≤ w) (hLength : pathLength ≤ w ^ 8)
    (hMassNonneg : 0 ≤ mass) (hMass : mass ≤ quota) (hQuota : w ^ 64 ≤ quota)
    (hLogNonneg : 0 ≤ logFactor) (hLog : logFactor ≤ w) :
    Discrepancy.scale pathLength mass * logFactor ≤ (⌊quota / w ^ 24⌋₊ : ℝ) := by
  have hwPos : 0 < w := by linarith
  have hwOne : 1 ≤ w := by linarith
  have hQuotaNonneg : 0 ≤ quota := (pow_nonneg hwPos.le _).trans hQuota
  have hPath : pathLength ≤ quota / w ^ 28 := by
    apply (le_div_iff₀ (pow_pos hwPos 28)).mpr
    calc
      _ ≤ w ^ 8 * w ^ 28 := mul_le_mul_of_nonneg_right hLength (by positivity)
      _ = w ^ 36 := (pow_add w 8 28).symm
      _ ≤ _ := (pow_le_pow_right₀ hwOne (by decide : 36 ≤ 64)).trans hQuota
  have hSqrt : Real.sqrt (pathLength * mass) ≤ quota / w ^ 28 := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [div_pow, ← pow_mul]
    apply (le_div_iff₀ (pow_pos hwPos 56)).mpr
    calc
      _ ≤ (w ^ 8 * quota) * w ^ 56 := mul_le_mul_of_nonneg_right
        (mul_le_mul hLength hMass hMassNonneg (by positivity)) (by positivity)
      _ = quota * w ^ 64 := by rw [show (64 : ℕ) = 8 + 56 by decide, pow_add]; ring
      _ ≤ quota ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hQuota hQuotaNonneg
  have hTriple : 128 ≤ w ^ 3 := by
    exact (by norm_num : (128 : ℝ) ≤ 6 ^ (3 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hw 3)
  have hMargin : 64 * (quota / w ^ 28 + quota / w ^ 28) * w / 2 ≤ (quota / w ^ 24) / 2 := by
    have hScale : 128 * w ≤ w ^ 4 := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right hTriple hwPos.le
    apply (le_div_iff₀ (show (0 : ℝ) < 2 by norm_num)).mpr
    simp only [div_mul_cancel₀ _ (show (2 : ℝ) ≠ 0 by norm_num)]
    apply (le_div_iff₀ (pow_pos hwPos 24)).mpr
    calc
      _ = (quota / w ^ 28) * ((128 * w) * w ^ 24) := by ring
      _ ≤ (quota / w ^ 28) * (w ^ 4 * w ^ 24) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hScale (by positivity)) (by positivity)
      _ = quota := by rw [← pow_add]; exact div_mul_cancel₀ _ (pow_ne_zero 28 hwPos.ne')
  have hScaleLE : Discrepancy.scale pathLength mass * logFactor ≤ (quota / w ^ 24) / 2 := by
    unfold Discrepancy.scale
    calc
      _ ≤ (32 * (quota / w ^ 28 + quota / w ^ 28)) * w := by
        apply mul_le_mul _ hLog hLogNonneg (by positivity)
        exact mul_le_mul_of_nonneg_left (add_le_add hSqrt hPath) (by norm_num)
      _ = 64 * (quota / w ^ 28 + quota / w ^ 28) * w / 2 := by ring
      _ ≤ _ := hMargin
  have hQtwo : 2 ≤ quota / w ^ 24 := by
    apply (le_div_iff₀ (pow_pos hwPos 24)).mpr
    calc
      _ ≤ w * w ^ 24 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = w ^ 25 := (pow_succ' w 24).symm
      _ ≤ _ := (pow_le_pow_right₀ hwOne (by decide : 25 ≤ 64)).trans hQuota
  have hFloor := Nat.lt_floor_add_one (quota / w ^ 24)
  exact hScaleLE.trans (by linarith)

end HarmoniousTrees.Compact
