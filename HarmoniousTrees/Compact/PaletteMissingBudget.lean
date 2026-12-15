module

public import HarmoniousTrees.Compact.MissingFibre

@[expose] public section

/-! The affine collision count leaves room for the last nonleaf label. -/

namespace HarmoniousTrees.Compact

set_option maxRecDepth 3500 in
theorem palette_missing_budget_of_bounds {n I D rows cols neighbors attain s deg : ℕ} {w : ℝ}
    (hn : 0 < n) (hw : 64 ≤ w) (hI : 4 * (1152 * D + 16) ≤ I)
    (hSparse : (I : ℝ) ≤ (n : ℝ) / w ^ 100)
    (hRows : rows ≤ I) (hCols : cols ≤ I) (hNeighbors : neighbors ≤ 2)
    (hDegree : deg * I ≤ 8 * n) (hClass : I ≤ 8 * s)
    (hOccupancy : (attain : ℝ) ≤ 36 * w * I * s / n + 144 * D) :
    rows + neighbors * cols + attain * (n / s) + neighbors * deg < n := by
  have hIpos : 0 < I := by omega
  have hs : 0 < s := by omega
  have hIposR : 0 < (I : ℝ) := Nat.cast_pos.mpr hIpos
  have hsR : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hwR : 0 < w := by linarith
  have hwOne : 1 ≤ w := by linarith
  have hDiv : ((n / s : ℕ) : ℝ) ≤ (n : ℝ) / s := by
    apply (le_div_iff₀ hsR).mpr
    exact_mod_cast Nat.div_mul_le_self n s
  have hInv : (n : ℝ) / s ≤ 8 * n / I := by
    have hmul : (I : ℝ) ≤ 8 * s := by exact_mod_cast hClass
    apply (div_le_div_iff₀ hsR hIposR).mpr
    linarith only [mul_le_mul_of_nonneg_left hmul hnR.le]
  have hDegree' : (deg : ℝ) ≤ 8 * n / I := by
    apply (le_div_iff₀ hIposR).mpr
    exact_mod_cast hDegree
  have hAttain : (attain : ℝ) * ((n / s : ℕ) : ℝ) ≤ 36 * w * I + (1152 * D) * n / I := by
    calc
      _ ≤ (attain : ℝ) * ((n : ℝ) / s) := mul_le_mul_of_nonneg_left hDiv (Nat.cast_nonneg _)
      _ ≤ (36 * w * I * s / n + 144 * D) * ((n : ℝ) / s) :=
        mul_le_mul_of_nonneg_right hOccupancy (by positivity)
      _ = 36 * w * I + (144 * D) * ((n : ℝ) / s) := by field_simp [hnR.ne', hsR.ne']
      _ ≤ 36 * w * I + (144 * D) * (8 * n / I) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hInv (by positivity))
      _ = _ := by ring
  have hDirect : (3 + 36 * w) * (I : ℝ) ≤ n / 2 := by
    have hPow : (78 : ℝ) ≤ w ^ 99 := by
      calc
        _ ≤ w ^ (2 : ℕ) := by nlinarith only [hw]
        _ ≤ _ := pow_le_pow_right₀ hwOne (by decide : 2 ≤ 99)
    have hRatio : ((39 : ℝ) / w ^ 99) ≤ 1 / 2 :=
      (div_le_iff₀ (pow_pos hwR _)).mpr (by linarith)
    calc
      _ ≤ (39 * w) * I := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      _ ≤ (39 * w) * ((n : ℝ) / w ^ 100) := mul_le_mul_of_nonneg_left hSparse (by positivity)
      _ = (39 / w ^ 99) * n := by
        rw [show w ^ 100 = w ^ 99 * w by rw [show 100 = 99 + 1 by decide, pow_add, pow_one]]
        field_simp [hwR.ne']
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hRatio hnR.le]
  have hIndirect : ((1152 * D + 16 : ℝ) * n) / I ≤ n / 4 := by
    have hlarge : 4 * (1152 * (D : ℝ) + 16) ≤ I := by exact_mod_cast hI
    apply (div_le_div_iff₀ hIposR (by norm_num : (0 : ℝ) < 4)).mpr
    linarith only [mul_le_mul_of_nonneg_right hlarge hnR.le]
  have hRows' : (rows : ℝ) ≤ I := by exact_mod_cast hRows
  have hCols' : (cols : ℝ) ≤ I := by exact_mod_cast hCols
  have hNeigh' : (neighbors : ℝ) ≤ 2 := by exact_mod_cast hNeighbors
  have hOld : (rows : ℝ) + (neighbors : ℝ) * cols ≤ 3 * I := by
    linarith only [hRows', mul_le_mul hNeigh' hCols' (Nat.cast_nonneg cols) (by norm_num : (0 : ℝ) ≤ 2)]
  have hNew : (neighbors : ℝ) * deg ≤ 16 * n / I := by
    have he := mul_le_mul hNeigh' hDegree' (Nat.cast_nonneg deg) (by norm_num : (0 : ℝ) ≤ 2)
    exact he.trans_eq (by ring)
  exact_mod_cast (show (rows : ℝ) + (neighbors : ℝ) * cols + (attain : ℝ) * ((n / s : ℕ) : ℝ) +
      (neighbors : ℝ) * deg < n by
    calc
      _ ≤ (3 + 36 * w) * (I : ℝ) + ((1152 * D + 16 : ℝ) * n) / I := by
        rw [add_mul, add_mul (1152 * (D : ℝ)) 16 (n : ℝ), add_div]
        linarith only [hOld, hAttain, hNew]
      _ < _ := by linarith only [hDirect, hIndirect, hnR])

end HarmoniousTrees.Compact
