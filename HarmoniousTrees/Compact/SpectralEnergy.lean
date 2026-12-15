module

public import HarmoniousTrees.Discrepancy

@[expose] public section

/-! Converting the path energy comparison into the spectral input for rounding. -/

namespace HarmoniousTrees.Compact

open Finset Discrepancy
open scoped BigOperators

variable {V : Type*} [Fintype V]

theorem centered_pair_energy (f : V → ℝ) (hf : ∑ x, f x = 0) :
    (∑ x, ∑ y, (f x - f y) ^ 2) = 2 * (Fintype.card V : ℝ) * ∑ x, (f x) ^ 2 := by
  calc
    _ = ∑ x, ∑ y, (f x ^ 2 + f y ^ 2 - 2 * f x * f y) := by
      exact sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => by ring))
    _ = _ := by
      simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, hf, mul_zero,
        sub_zero, sum_const, card_univ, nsmul_eq_mul]
      ring

def matrixEnergy (X : Matrix V V ℝ) (f g : V → ℝ) : ℝ :=
  ∑ x, ∑ y, X x y * (f x - g y) ^ 2

theorem stochastic_energy (X : Matrix V V ℝ) (hX : DoublyStochastic X) (f g : V → ℝ) :
    matrixEnergy X f g = (∑ x, f x ^ 2) + (∑ y, g y ^ 2) -
      2 * (∑ x, f x * ∑ y, X x y * g y) := by
  have hRow (x : V) : (∑ y, X x y * f x ^ 2) = f x ^ 2 := by
    rw [← sum_mul, hX.rows, one_mul]
  have hCol : (∑ x, ∑ y, X x y * g y ^ 2) = ∑ y, g y ^ 2 := by
    rw [sum_comm]
    simp only [← sum_mul, hX.columns, one_mul]
  have hMix (x : V) : (∑ y, X x y * (2 * f x * g y)) = 2 * (f x * ∑ y, X x y * g y) := by
    simp only [mul_sum]
    exact sum_congr rfl (fun y _ => by ring)
  unfold matrixEnergy
  calc
    _ = ∑ x, ∑ y, (X x y * f x ^ 2 + X x y * g y ^ 2 - X x y * (2 * f x * g y)) := by
      exact sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => by ring))
    _ = _ := by simp only [sum_sub_distrib, sum_add_distrib, hRow, hCol, hMix, ← mul_sum]

private theorem normalized_unit (w : EuclideanSpace ℝ V) (hw : 0 < ‖w‖) :
    ∑ i, (w i / ‖w‖) ^ 2 = 1 := by
  simp only [div_pow, ← sum_div, ← EuclideanSpace.real_norm_sq_eq, div_self (pow_ne_zero _ hw.ne')]

/-- The energy comparison for unit vectors gives the mean-zero norm bound
used by the verified quantitative rounding theorem. -/
theorem mean_zero_norm_of_path_energy [DecidableEq V] (X : Matrix V V ℝ) (hX : DoublyStochastic X)
    {D : ℝ} (hD : 1 ≤ D)
    (hEnergy : ∀ f g : V → ℝ, (∑ x, f x) = 0 → (∑ x, f x ^ 2) = 1 → (∑ y, g y ^ 2) = 1 →
      2 ≤ D * matrixEnergy X f g)
    (v : EuclideanSpace ℝ V) (hv : ∑ i, v i = 0) :
    ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) X v‖ ≤ (1 - 1 / D) * ‖v‖ := by
  let M := Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) X
  let u := M v
  change ‖u‖ ≤ (1 - 1 / D) * ‖v‖
  have hDpos : 0 < D := by linarith
  have hNonneg : 0 ≤ 1 - 1 / D := sub_nonneg.mpr ((div_le_one hDpos).mpr hD)
  by_cases hu : ‖u‖ = 0
  · rw [hu]
    exact mul_nonneg hNonneg (norm_nonneg _)
  have hUpos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu)
  have hVpos : 0 < ‖v‖ := by
    by_contra hn
    have hz : v = 0 := norm_eq_zero.mp (le_antisymm (le_of_not_gt hn) (norm_nonneg _))
    exact hu (by simp [u, hz])
  have hAction (i : V) : u i = ∑ j, X i j * v j := rfl
  have hMean : ∑ i, u i = 0 := by
    simp only [hAction]
    rw [sum_comm]
    simp only [← sum_mul, hX.columns, one_mul, hv]
  let f (i : V) := u i / ‖u‖
  let g (i : V) := v i / ‖v‖
  have hf : ∑ i, f i = 0 := by simp only [f, ← sum_div, hMean, zero_div]
  have hDot (i : V) : (∑ j, X i j * g j) = u i / ‖v‖ := by
    simp only [g, ← mul_div_assoc, ← sum_div, hAction]
  have hCross : ∑ i, f i * (∑ j, X i j * g j) = ‖u‖ / ‖v‖ := by
    simp only [hDot, f, div_mul_div_comm, ← pow_two, ← sum_div, ← EuclideanSpace.real_norm_sq_eq]
    field_simp
  have hMain := hEnergy f g hf (normalized_unit u hUpos) (normalized_unit v hVpos)
  rw [stochastic_energy X hX f g, normalized_unit u hUpos, normalized_unit v hVpos, hCross] at hMain
  have hLeak : 2 / D ≤ 2 - 2 * (‖u‖ / ‖v‖) := by
    apply (div_le_iff₀ hDpos).mpr
    linarith [hMain]
  rw [show (2 : ℝ) / D = 2 * (1 / D) by ring] at hLeak
  exact (div_le_iff₀ hVpos).mp (by linarith [hLeak])

end HarmoniousTrees.Compact
