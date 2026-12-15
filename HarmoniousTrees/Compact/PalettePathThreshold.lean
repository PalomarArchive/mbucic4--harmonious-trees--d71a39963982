module

public import HarmoniousTrees.Compact.PalettePathScales

@[expose] public section

/-! Simultaneous thresholds for the two halves of a live walk and its three load estimates. -/

namespace HarmoniousTrees.Compact

open Filter

def paletteJoinedLength (D r : ℕ) : ℕ :=
  (2 + 4 * D * (r - 1)) + (2 + 4 * D * (r - 1))

theorem palette_joined_length_le {D r : ℕ} {w : ℝ} (hw : 4 + 8 * (D : ℝ) ≤ w)
    (hr : ((r - 1 : ℕ) : ℝ) ≤ w) :
    (paletteJoinedLength D r : ℝ) ≤ w ^ 2 := by
  have hw₀ : 1 ≤ w := by linarith [Nat.cast_nonneg (α := ℝ) D]
  unfold paletteJoinedLength
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) D)
  have h₂ := mul_le_mul_of_nonneg_right hw (zero_le_one.trans hw₀)
  nlinarith

structure PalettePathBudget (n D r : ℕ) (w δ : ℝ) : Prop where
  n_large : 4 ≤ n
  w_large : 64 ≤ w
  log_bound : Real.log (8 * (n : ℝ)) ≤ w
  length : (paletteJoinedLength D r : ℝ) ≤ w ^ 2
  nonneg : 0 ≤ δ
  survival : (2 + 4 * (D : ℝ)) * (2 * δ) ≤ 1 / 4
  load : 8 * (2 + 16 * (D : ℝ) ^ 2) * (r + 1) ≤ w ^ 2
  deficit : ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) / w ^ 20 →
    4 * (2 + 16 * (D : ℝ) ^ 2) * (δ + (m : ℝ) / ((n : ℝ) - m) * (r + 1)) ≤ 1 / 4

theorem eventually_palette_path_budget (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, K ≤ p →
      PalettePathBudget n paletteDimension (paletteRadix n) (scale n)
        (C * (1 / (p : ℝ) + 1 / scale n ^ 16)) := by
  let D : ℝ := paletteDimension
  let A := 2 + 16 * D ^ 2
  let S := 16 * (2 + 4 * D) * C
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  obtain ⟨K,hK⟩ := exists_nat_gt (max 1 (max S (48 * A * C)))
  refine ⟨K, ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℕ), eventually_palette_log_bound,
    (tendsto_atTop.mp tendsto_palette_scale) 64,
    (tendsto_atTop.mp tendsto_palette_scale) S,
    (tendsto_atTop.mp tendsto_palette_scale) (48 * A * (C + 6)),
    (tendsto_atTop.mp tendsto_palette_scale) (4 + 8 * D),
    (tendsto_atTop.mp tendsto_palette_scale) (24 * A)] with n hn hl hw hs ha hd hload p hp
  have hp' : max 1 (max S (48 * A * C)) ≤ (p : ℝ) := hK.le.trans (by exact_mod_cast hp)
  obtain ⟨hp₁,hp₂,hp₃⟩ := (show 1 ≤ (p : ℝ) ∧ S ≤ p ∧ 48 * A * C ≤ p by
    simpa only [max_le_iff] using hp')
  have hw₀ : 0 < scale n := by linarith
  have hr : (paletteRadix n : ℝ) + 1 ≤ 3 * scale n := by linarith [palette_radix_bound n]
  have hsub : ((paletteRadix n - 1 : ℕ) : ℝ) ≤ scale n := by
    rw [paletteRadix, Nat.add_sub_cancel]
    exact Nat.floor_le hw₀.le
  refine ⟨hn,hw,hl,palette_joined_length_le hd hsub,by positivity,
    palette_raw_survival_budget hp₁ (by linarith) hp₂ hs,?_,?_⟩
  · calc
      _ ≤ 8 * A * (3 * scale n) := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 8 * A)
      _ = 24 * A * scale n := by ring
      _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right hload hw₀.le
  · intro m hm
    exact palette_weighted_join_budget (Nat.cast_pos.mpr (by omega : 0 < n)) (by linarith)
      (Nat.cast_nonneg _) hr hm hA hC hp₁ hp₃ ha

end HarmoniousTrees.Compact
