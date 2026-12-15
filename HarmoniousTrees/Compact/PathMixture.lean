module

public import HarmoniousTrees.Compact.JoinedWalk

@[expose] public section

/-! First choose a live destination, then sample a pair of walks that meet. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact

variable {V : Type*} [Fintype V] {Outcome : V → Type*} [∀ v, Fintype (Outcome v)]

noncomputable def dependentLaw (dest : FiniteLaw V) (choose : ∀ v, FiniteLaw (Outcome v)) :
    FiniteLaw (Σ v, Outcome v) where
  weight p := dest.weight p.1 * (choose p.1).weight p.2
  nonnegative p := mul_nonneg (dest.nonnegative p.1) ((choose p.1).nonnegative p.2)
  total := by
    rw [Fintype.sum_sigma]
    simp only [← mul_sum]
    calc
      _ = ∑ v, dest.weight v := sum_congr rfl (fun v _ => by rw [(choose v).total, mul_one])
      _ = _ := dest.total

theorem expect_dependentLaw (dest : FiniteLaw V) (choose : ∀ v, FiniteLaw (Outcome v))
    (f : (Σ v, Outcome v) → ℝ) :
    (dependentLaw dest choose).expect f = dest.expect (fun v => (choose v).expect (fun p => f ⟨v, p⟩)) := by
  unfold FiniteLaw.expect
  rw [Fintype.sum_sigma]
  simp only [dependentLaw, mul_sum, mul_assoc]

theorem probability_dependentLaw_destination (dest : FiniteLaw V) (choose : ∀ v, FiniteLaw (Outcome v))
    (test : V → Prop) : (dependentLaw dest choose).probability (fun p => test p.1) = dest.probability test := by
  classical
  unfold FiniteLaw.probability
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro v _
  by_cases h : test v
  · simp only [h, ite_true, dependentLaw, ← mul_sum]
    rw [(choose v).total, mul_one]
  · simp only [h, ite_false, sum_const_zero]

/-- Uniform mixing preserves the per-start forward cost and assigns the mean
of the reverse costs to that start. -/
theorem uniform_destination_cost_le [Nonempty V] (choose : ∀ v, FiniteLaw (Outcome v))
    (f : (Σ v, Outcome v) → ℝ) (forward : ℝ) (reverse : V → ℝ)
    (hCost : ∀ v, (choose v).expect (fun p => f ⟨v, p⟩) ≤ 2 * (forward + reverse v)) :
    (dependentLaw (FiniteLaw.uniform V) choose).expect f ≤
      2 * (forward + (∑ v, reverse v) / (Fintype.card V : ℝ)) := by
  rw [expect_dependentLaw]
  apply ((FiniteLaw.uniform V).expect_le hCost).trans_eq
  rw [FiniteLaw.expect_mul_left, FiniteLaw.expect_add, FiniteLaw.expect_const]
  have h : (FiniteLaw.uniform V).expect reverse = (∑ v, reverse v) / (Fintype.card V : ℝ) := by
    simp only [FiniteLaw.expect, FiniteLaw.uniform, div_eq_mul_inv, mul_comm, sum_mul]
  rw [h]

variable {U : Type*} [Fintype U]

/-- Summing the joined costs against arbitrary source masses charges the
reverse costs against the source mass spread uniformly over the live side. -/
theorem joined_cost_with_source_mass (mass forward joinedCost : U → ℝ) (reverse : V → ℝ)
    (hMass : ∀ x, 0 ≤ mass x)
    (hCost : ∀ x, joinedCost x ≤ 2 * (forward x + (∑ v, reverse v) / (Fintype.card V : ℝ))) :
    (∑ x, mass x * joinedCost x) ≤
      2 * ((∑ x, mass x * forward x) + ((∑ x, mass x) / (Fintype.card V : ℝ)) * ∑ v, reverse v) := by
  have hPoint (x : U) := mul_le_mul_of_nonneg_left (hCost x) (hMass x)
  apply (sum_le_sum (fun x (_ : x ∈ univ) => hPoint x)).trans_eq
  simp only [mul_left_comm (mass _), mul_add, ← mul_sum, sum_add_distrib, ← sum_mul]
  ring

end HarmoniousTrees.Compact
