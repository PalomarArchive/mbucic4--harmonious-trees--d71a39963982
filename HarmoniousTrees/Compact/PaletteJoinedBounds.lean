module

public import HarmoniousTrees.Compact.PathMixture

@[expose] public section

/-! Load budgets after joining two independently sampled walks to a common endpoint. -/

namespace HarmoniousTrees.Compact

open Finset

variable {V : Type*} [Fintype V] [Nonempty V]

theorem joined_unit_cost_le (raw joined : V → ℝ) (B : ℝ)
    (hBound : ∑ x, raw x ≤ B)
    (hJoin : ∀ x, joined x ≤ 2 * (raw x + (∑ y, raw y) / (Fintype.card V : ℝ))) :
    (∑ x, joined x) ≤ 4 * B := by
  have hCard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  calc
    _ ≤ ∑ x, 2 * (raw x + (∑ y, raw y) / (Fintype.card V : ℝ)) :=
      sum_le_sum (fun x _ => hJoin x)
    _ = 4 * ∑ x, raw x := by
      simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
      field_simp [hCard.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hBound (by norm_num)

omit [Nonempty V] in
theorem joined_weighted_cost_le (mass raw joined : V → ℝ) {B C m : ℝ}
    (hMass : ∀ x, 0 ≤ mass x) (hTotal : ∑ x, mass x ≤ m)
    (hRaw₀ : ∀ x, 0 ≤ raw x) (hRaw : ∑ x, raw x ≤ B)
    (hWeighted : ∑ x, mass x * raw x ≤ C)
    (hJoin : ∀ x, joined x ≤ 2 * (raw x + (∑ y, raw y) / (Fintype.card V : ℝ))) :
    (∑ x, mass x * joined x) ≤ 2 * (C + (m / (Fintype.card V : ℝ)) * B) := by
  have hMass₀ : 0 ≤ (∑ x, mass x) := sum_nonneg (fun x _ => hMass x)
  have hRawMass₀ : 0 ≤ (∑ x, raw x) := sum_nonneg (fun x _ => hRaw₀ x)
  have hM : 0 ≤ m := hMass₀.trans hTotal
  exact (joined_cost_with_source_mass mass raw joined raw hMass hJoin).trans
    (mul_le_mul_of_nonneg_left (add_le_add hWeighted
      (mul_le_mul (div_le_div_of_nonneg_right hTotal (Nat.cast_nonneg _)) hRaw hRawMass₀
        (div_nonneg hM (Nat.cast_nonneg _)))) (by norm_num))

theorem joined_total_weighted_cost_le (mass raw joined : V → ℝ) {B m : ℝ}
    (hMass : ∀ x, 0 ≤ mass x) (hTotal : ∑ x, mass x ≤ m)
    (hB : 0 ≤ B) (hRaw : ∀ x, raw x ≤ B)
    (hJoin : ∀ x, joined x ≤ 2 * (raw x + (∑ y, raw y) / (Fintype.card V : ℝ))) :
    (∑ x, mass x * joined x) ≤ 4 * m * B := by
  have hCard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hMean : (∑ y, raw y) / (Fintype.card V : ℝ) ≤ B := by
    rw [div_le_iff₀ hCard]
    have h := sum_le_sum (fun y (_ : y ∈ univ) => hRaw y)
    simpa [sum_const, nsmul_eq_mul, mul_comm] using h
  have hPoint (x : V) : joined x ≤ 4 * B := (hJoin x).trans (by linarith [hRaw x])
  calc
    _ ≤ ∑ x, mass x * (4 * B) := sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hPoint x) (hMass x))
    _ = (∑ x, mass x) * (4 * B) := by rw [sum_mul]
    _ ≤ m * (4 * B) := mul_le_mul_of_nonneg_right hTotal (by positivity)
    _ = _ := by ring

end HarmoniousTrees.Compact
