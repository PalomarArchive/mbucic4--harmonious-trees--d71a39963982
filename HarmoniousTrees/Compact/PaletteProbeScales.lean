module

public import HarmoniousTrees.Compact.PaletteCoreProbeBound

@[expose] public section

/-! Bound the unweighted probes and all three mean terms by powers of the common scale. -/

namespace HarmoniousTrees.Compact

def paletteProbeCap (D : ℕ) : ℕ := 1 + 144 * D

theorem paletteProbeCap_pos (D : ℕ) : 1 ≤ paletteProbeCap D := by
  unfold paletteProbeCap
  omega

set_option maxRecDepth 4096 in
theorem palette_core_small_of_sparse {n D I r : ℕ} {w : ℝ}
    (hn : 0 < n) (hw : 324 ≤ w) (hLog : Real.log (n : ℝ) / Real.log w = D)
    (hSparse : (I : ℝ) ≤ (n : ℝ) / w ^ 100) (hR : (r : ℝ) ≤ 2 * w) :
    paletteCoreProbeBound n I ((r + 1) ^ 2) w ≤ paletteProbeCap D := by
  have hw₁ : 1 ≤ w := by linarith only [hw]
  have hw₀ : 0 < w := zero_lt_one.trans_le hw₁
  have hr : (r : ℝ) + 1 ≤ 3 * w := by linarith only [hR,hw₁]
  have hCost : w * (36 * ((r : ℝ) + 1) ^ 2) ≤ w ^ 100 := by
    calc
      _ ≤ w * (36 * (3*w) ^ 2) := by gcongr
      _ = 324 * w ^ 3 := by ring
      _ ≤ w * w ^ 3 := mul_le_mul_of_nonneg_right hw (by positivity)
      _ = w ^ 4 := by ring
      _ ≤ _ := pow_le_pow_right₀ hw₁ (by decide : 4 ≤ 100)
  have hI := (le_div_iff₀ (pow_pos hw₀ 100)).mp hSparse
  have hDirect : w * (36 * (I : ℝ) * ((r : ℝ) + 1) ^ 2 / n) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n),one_mul]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hCost (Nat.cast_nonneg I)).trans hI)
    exact le_of_eq (by ring)
  unfold paletteCoreProbeBound paletteProbeCap
  push_cast
  apply add_le_add hDirect
  rw [← hLog]
  exact le_of_eq (by ring)

theorem palette_mean_scale {w n r I b : ℝ}
    (hn : 0 < n) (hw : 1 ≤ w) (hr : 0 ≤ r) (hR : r ≤ 2 * w)
    (hI : 0 ≤ I) (hb : 0 ≤ b) (hSparse : I ≤ n / w ^ 100) (hSites : b ≤ 2 * n / w ^ 36) :
    w * (4 * (2 * (r + 1) / n) * (2 * I)) + w * (2 * b * (r + 1) / n) +
      w * (2 * (n / w ^ 21) * (r + 1) / n) ≤ 120 * (1 / w ^ 16) := by
  have hw₀ : 0 < w := zero_lt_one.trans_le hw
  have hRad : r + 1 ≤ 3 * w := by linarith only [hR,hw]
  have hTwo : n ≤ 2 * n := by linarith only [hn]
  have hCore : I ≤ 2 * n / w ^ 18 :=
    (hSparse.trans (div_le_div_of_nonneg_right hTwo (by positivity))).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hw (by decide : 18 ≤ 100)))
  have hLeaf : b ≤ 2 * n / w ^ 18 :=
    hSites.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hw (by decide : 18 ≤ 36)))
  have hRes : n / w ^ 21 ≤ 2 * n / w ^ 18 :=
    (div_le_div_of_nonneg_right hTwo (by positivity : 0 ≤ w ^ 21)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hw (by decide : 18 ≤ 21)))
  calc
    _ ≤ w * (4 * (2 * (3*w) / n) * (2 * (2*n/w^18))) +
        w * (2 * (2*n/w^18) * (3*w) / n) +
        w * (2 * (2*n/w^18) * (3*w) / n) := by
      gcongr
    _ = _ := by field_simp <;> ring

noncomputable def paletteTailCoefficient (D B : ℕ) : ℝ :=
  16 * (4 * (D : ℝ) * 328 * B + 3 * ((B : ℝ) + 1) + 4 * D * (B + 1) +
    4 * D * (8 * (D : ℝ) + 8) * (B + 1))

theorem paletteTailCoefficient_nonneg (D B : ℕ) : 0 ≤ paletteTailCoefficient D B := by
  unfold paletteTailCoefficient
  positivity

end HarmoniousTrees.Compact
