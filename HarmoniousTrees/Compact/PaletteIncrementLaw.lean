module

public import HarmoniousTrees.Compact.PalettePairTests

@[expose] public section

/-! Reject the exceptional trade increments together with the graph tests. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact

private theorem law_after_test {A : Type*} [Fintype A]
    (law : FiniteLaw A) (good : A → Prop) (hHalf : 1 / 2 ≤ law.probability good) :
    ∃ next : FiniteLaw A, (∀ p, 0 < next.weight p → good p ∧ 0 < law.weight p) ∧
      (∀ f : A → ℝ, (∀ x, 0 ≤ f x) → next.expect f ≤ 2 * law.expect f) := by
  classical
  let total := law.probability good
  have hPos : 0 < total := by dsimp only [total]; linarith
  let next : FiniteLaw A := {
    weight := fun x => (if good x then law.weight x else 0) / total
    nonnegative := fun x => div_nonneg (by split_ifs <;> first | exact law.nonnegative _ | rfl) hPos.le
    total := by
      rw [← sum_div]
      change total / total = 1
      exact div_self hPos.ne' }
  refine ⟨next, ?_, ?_⟩
  · intro p hp
    change 0 < (if good p then law.weight p else 0) / total at hp
    by_cases h : good p
    · exact ⟨h, (div_pos_iff_of_pos_right hPos).mp (by simpa only [h, ite_true] using hp)⟩
    · simp [h] at hp
  · intro f hf
    simp only [FiniteLaw.expect, mul_sum]
    apply sum_le_sum
    intro x _
    have hw : next.weight x ≤ 2 * law.weight x := by
      change (if good x then law.weight x else 0) / total ≤ _
      rw [div_le_iff₀ hPos]
      by_cases h : good x
      · rw [ite_eq_left h]
        have ht : 1 ≤ 2 * total := by dsimp only [total]; linarith
        nlinarith [mul_le_mul_of_nonneg_left ht (law.nonnegative x)]
      · rw [ite_eq_right h]
        exact mul_nonneg (mul_nonneg zero_le_two (law.nonnegative x)) hPos.le
    exact (mul_le_mul_of_nonneg_right hw (hf x)).trans_eq (by ring)

theorem exists_increment_tested_law {n : ℕ} [NeZero n]
    (law : FiniteLaw (ZMod n × ZMod n × ZMod n)) (d : ZMod n) (bad : Finset (ZMod n))
    (hDom : ∀ f : ZMod n × ZMod n × ZMod n → ℝ, (∀ x, 0 ≤ f x) →
      law.expect f ≤ 2 * (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).expect f)
    (hBudget : 8 * bad.card ≤ n) :
    ∃ next : FiniteLaw (ZMod n × ZMod n × ZMod n),
      (∀ p, 0 < next.weight p → 0 < law.weight p ∧
        quartet d p 1 - quartet d p 0 ∉ bad ∧ quartet d p 3 - quartet d p 2 ∉ bad) ∧
      (∀ f : ZMod n × ZMod n × ZMod n → ℝ, (∀ x, 0 ≤ f x) →
        next.expect f ≤ 4 * (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).expect f) := by
  let E (p : ZMod n × ZMod n × ZMod n) := quartet d p 1 - quartet d p 0 ∈ bad
  let F (p : ZMod n × ZMod n × ZMod n) := quartet d p 3 - quartet d p 2 ∈ bad
  let good (p : ZMod n × ZMod n × ZMod n) := ¬ E p ∧ ¬ F p
  have hE : law.probability E ≤ 2 * (bad.card : ℝ) / n := by
    refine (probability_le_of_expect_domination law _ 2 hDom E).trans_eq ?_
    rw [show (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).probability E = (bad.card : ℝ) / n from
      by simpa only [ZMod.card] using quartet_probability_increment d (show (0 : Fin 4) ≠ 1 by decide) bad]
    ring
  have hF : law.probability F ≤ 2 * (bad.card : ℝ) / n := by
    refine (probability_le_of_expect_domination law _ 2 hDom F).trans_eq ?_
    rw [show (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).probability F = (bad.card : ℝ) / n from
      by simpa only [ZMod.card] using quartet_probability_increment d (show (2 : Fin 4) ≠ 3 by decide) bad]
    ring
  have hFail : law.probability (fun p => ¬ good p) ≤ 1 / 2 := by
    have hEvent (p : ZMod n × ZMod n × ZMod n) : ¬ good p → E p ∨ F p := by
      dsimp only [good]
      tauto
    have h := (law.probability_mono hEvent).trans ((law.probability_or_le E F).trans (add_le_add hE hF))
    refine h.trans ?_
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    have hb : 8 * (bad.card : ℝ) ≤ n := by exact_mod_cast hBudget
    rw [← add_div, div_le_iff₀ hn]
    linarith
  rw [FiniteLaw.probability_not] at hFail
  obtain ⟨next, hSupport, hLoad⟩ := law_after_test law good (by linarith)
  refine ⟨next, fun p hp => ?_, fun f hf => ?_⟩
  · obtain ⟨h, hl⟩ := hSupport p hp
    exact ⟨hl, h.1, h.2⟩
  · linarith [hLoad f hf, hDom f hf]

end HarmoniousTrees.Compact
