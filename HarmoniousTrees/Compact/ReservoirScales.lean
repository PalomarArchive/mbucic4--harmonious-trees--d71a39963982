module

public import HarmoniousTrees.Compact.DigitMargin
public import HarmoniousTrees.Compact.OrdinaryCore
public import HarmoniousTrees.Compact.LayoutBudget

@[expose] public section

/-! One fixed linear scale supplies the ordinary-label bound, the affine
avoidance interval, and the digit-pair allocation for all large cores. -/

namespace HarmoniousTrees.Compact

theorem provider_candidate_count {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) {I candidates : ℕ}
    (hCandidates : α * (I : ℝ) ≤ (candidates : ℝ)) :
    let B := ⌈100 / α⌉₊
    100 ≤ B ∧ 100 * (I / B) ≤ candidates := by
  let B : ℕ := ⌈100 / α⌉₊
  have hCeil : 100 / α ≤ (B : ℝ) := Nat.le_ceil _
  have h100 : 100 ≤ (100 : ℝ) / α := (le_div_iff₀ hα).mpr (by nlinarith)
  have hB : (100 : ℝ) ≤ (B : ℝ) := h100.trans hCeil
  refine ⟨by exact_mod_cast hB, ?_⟩
  have hProduct : (100 : ℝ) ≤ α * (B : ℝ) := by
    have h := (div_le_iff₀ hα).mp hCeil
    simpa only [mul_comm] using h
  have hDiv : ((I / B : ℕ) : ℝ) * (B : ℝ) ≤ (I : ℝ) := by exact_mod_cast Nat.div_mul_le_self I B
  have hBound : (100 : ℝ) * ((I / B : ℕ) : ℝ) ≤ (candidates : ℝ) := calc
    _ ≤ (α * (B : ℝ)) * ((I / B : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hProduct (by positivity)
    _ = α * (((I / B : ℕ) : ℝ) * (B : ℝ)) := by ring
    _ ≤ α * (I : ℝ) := mul_le_mul_of_nonneg_left hDiv hα.le
    _ ≤ _ := hCandidates
  exact_mod_cast hBound

theorem eventually_reservoir_scales (B k hubCap : ℕ) (hB : 100 ≤ B) :
    ∃ K I₀ : ℕ, 0 < K ∧ 2 * (16 * B + 24) * 27 ≤ K ∧
      ∀ I ≥ I₀,
        4 + 2 * k ≤ I / B ∧ k ≤ I ∧ 3 * B + 70 ≤ I ∧
        10 * hubCap ≤ K * I ∧ 10 * (ordinaryMagnitudeBound k 0 * I) ≤ K * I ∧
        0 < ceilSquareRoot I ∧ ceilSquareRoot I ≤ K * I ∧
        12 + 12 * k + 2 * (2 * (K * I) / ceilSquareRoot I + 1 + ceilSquareRoot I) +
          4 * batchCapacity B ≤ I / B := by
  let K := max 1 (max (10 * ordinaryMagnitudeBound k 0) (2 * (16 * B + 24) * 27))
  have hK : 0 < K := (by decide : 0 < 1).trans_le (le_max_left _ _)
  obtain ⟨N, hDigit⟩ := eventually_digit_margin B k K (by omega) hK
  let I₀ := max (max N (B * (4 + 2 * k))) (max k (max (3 * B + 70) (10 * hubCap)))
  refine ⟨K, I₀, hK, (le_max_right _ _).trans (le_max_right _ _), fun I hI => ?_⟩
  have hN : N ≤ I := (le_max_left _ _).trans ((le_max_left _ _).trans hI)
  have hMass : B * (4 + 2 * k) ≤ I := (le_max_right _ _).trans ((le_max_left _ _).trans hI)
  have hk : k ≤ I := (le_max_left _ _).trans ((le_max_right _ _).trans hI)
  have hBlarge : 3 * B + 70 ≤ I := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hI))
  have hHub : 10 * hubCap ≤ I := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hI))
  have hHub' : 10 * hubCap ≤ K * I := hHub.trans (by simpa using Nat.mul_le_mul_right I hK)
  have hLabel : 10 * (ordinaryMagnitudeBound k 0 * I) ≤ K * I := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right I ((le_max_left _ _).trans (le_max_right _ _))
  have hBpos : 0 < B := by omega
  have hProvider : 4 + 2 * k ≤ I / B := (Nat.le_div_iff_mul_le hBpos).mpr (by simpa [Nat.mul_comm] using hMass)
  exact ⟨hProvider, hk, hBlarge, hHub', hLabel, hDigit I hN⟩

end HarmoniousTrees.Compact
