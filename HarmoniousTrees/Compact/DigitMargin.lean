module

public import HarmoniousTrees.Compact.ProviderBudget
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

/-! The number of used digit values is sublinear in the number of providers.
This is an explicit finite threshold for the compact greedy argument. -/

namespace HarmoniousTrees.Compact

def ceilSquareRoot (n : ℕ) : ℕ := if n = 0 then 0 else (n - 1).sqrt + 1

theorem ceilSquareRoot_bounds {I : ℕ} (hI : 0 < I) :
    0 < ceilSquareRoot I ∧ ceilSquareRoot I ≤ I ∧
      I ≤ ceilSquareRoot I * ceilSquareRoot I ∧ ceilSquareRoot I ≤ I.sqrt + 1 := by
  rw [ceilSquareRoot, ite_eq_right hI.ne']
  have hLt := Nat.lt_succ_sqrt (I - 1)
  change I - 1 < ((I - 1).sqrt + 1) * ((I - 1).sqrt + 1) at hLt
  have hUpper := Nat.sqrt_le_self (I - 1)
  have hMono := Nat.sqrt_le_sqrt (Nat.sub_le I 1)
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- For fixed `B`, `k`, and `K`, eventually the exact integer margin in the
provider allocation holds with `Q = KI` and `M = ⌈√I⌉`. -/
theorem eventually_digit_margin (B k K : ℕ) (hB : 0 < B) (hK : 0 < K) :
    ∃ I₀ : ℕ, ∀ I ≥ I₀,
      0 < ceilSquareRoot I ∧ ceilSquareRoot I ≤ K * I ∧
      12 + 12 * k + 2 * (2 * (K * I) / ceilSquareRoot I + 1 + ceilSquareRoot I) +
        4 * batchCapacity B ≤ I / B := by
  let constant := 14 + 12 * k + 4 * batchCapacity B
  let slope := 2 * (2 * K + 1)
  let cut := max 1 (B * (constant + 2 * slope))
  refine ⟨cut * cut, fun I hI => ?_⟩
  let height := I.sqrt
  let M := ceilSquareRoot I
  have hCut : cut ≤ height := Nat.le_sqrt.mpr hI
  have hHeight : 1 ≤ height := (le_max_left _ _).trans hCut
  have hConst : B * (constant + 2 * slope) ≤ height := (le_max_right _ _).trans hCut
  have hHP : 0 < I := Nat.sqrt_pos.mp hHeight
  obtain ⟨hM, hMI, hSq, hMH⟩ := ceilSquareRoot_bounds hHP
  have hMQ : M ≤ K * I := hMI.trans (by simpa using Nat.mul_le_mul_right I hK)
  have hDiv : 2 * (K * I) / M ≤ (2 * K) * M := by
    apply Nat.div_le_of_le_mul
    calc
      _ = (2 * K) * I := by ring
      _ ≤ (2 * K) * (M * M) := Nat.mul_le_mul_left _ hSq
      _ = _ := by ring
  have hLinear : constant + slope * M ≤ (constant + 2 * slope) * height := calc
    _ ≤ constant + slope * (height + 1) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hMH) _
    _ = constant + slope * height + slope := by ring
    _ ≤ constant * height + slope * height + slope * height := by
      have hc : constant ≤ constant * height := by simpa using Nat.mul_le_mul_left constant hHeight
      have hs : slope ≤ slope * height := by simpa using Nat.mul_le_mul_left slope hHeight
      exact Nat.add_le_add (Nat.add_le_add hc le_rfl) hs
    _ = _ := by ring
  refine ⟨hM, hMQ, ?_⟩
  apply (Nat.le_div_iff_mul_le hB).mpr
  have hBound : 12 + 12 * k + 2 * (2 * (K * I) / M + 1 + M) + 4 * batchCapacity B ≤ constant + slope * M := calc
    _ ≤ 12 + 12 * k + 2 * ((2 * K) * M + 1 + M) + 4 * batchCapacity B := by omega
    _ = _ := by unfold constant slope; ring
  calc
    _ ≤ (constant + slope * M) * B := Nat.mul_le_mul_right _ hBound
    _ ≤ ((constant + 2 * slope) * height) * B := Nat.mul_le_mul_right _ hLinear
    _ = (B * (constant + 2 * slope)) * height := by ring
    _ ≤ height * height := Nat.mul_le_mul_right _ hConst
    _ ≤ I := Nat.sqrt_le I

end HarmoniousTrees.Compact
