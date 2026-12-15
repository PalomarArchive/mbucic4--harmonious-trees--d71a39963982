module

public import HarmoniousTrees.Compact.Quartet
public import HarmoniousTrees.Compact.PathConditioning

@[expose] public section

/-! Rejection sampling for injectivity and edge-colour tests on palette groups. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact

variable {G : Type*} [AddCommGroup G]

inductive QuartetTest (G : Type*) where
  | fixed (i : Fin 4) (value : G)
  | difference (i j : Fin 4) (distinct : i ≠ j) (value : G)

def QuartetTest.collision (test : QuartetTest G) (labels : Fin 4 → G) : Prop :=
  match test with
  | .fixed i value => labels i = value
  | .difference i j _ value => labels j - labels i = value

variable [Fintype G]

theorem QuartetTest.collision_probability (test : QuartetTest G) (d : G) :
    (FiniteLaw.uniform (G × G × G)).probability (fun p => test.collision (quartet d p)) =
      1 / (Fintype.card G : ℝ) := by
  classical
  cases test with
  | fixed i value =>
    change (FiniteLaw.uniform (G × G × G)).probability (fun p => quartet d p i = value) = _
    rw [quartet_probability_one d i (fun x => x = value), FiniteLaw.probability_atom]
    simp [FiniteLaw.uniform, one_div]
  | difference i j hij value =>
    simpa only [QuartetTest.collision, mem_singleton, card_singleton, Nat.cast_one] using
      quartet_probability_increment d hij {value}

/-- Conditioning on a menu of at most half as many collision tests as sites retains
at least half the uniform proposals and at most doubles each nonnegative expected load. -/
theorem exists_tested_quartet_law {I : Type*} [Fintype I]
    (test : I → QuartetTest G) (d : G) (hSize : 2 * Fintype.card I ≤ Fintype.card G) :
    ∃ law : FiniteLaw (G × G × G),
      (∀ p, 0 < law.weight p → ∀ i, ¬ (test i).collision (quartet d p)) ∧
      ∀ f : G × G × G → ℝ, (∀ p, 0 ≤ f p) →
        law.expect f ≤ 2 * (FiniteLaw.uniform (G × G × G)).expect f := by
  classical
  let base := FiniteLaw.uniform (G × G × G)
  let good (p : G × G × G) := ∀ i, ¬ (test i).collision (quartet d p)
  have hNat : 2 * (Fintype.card I : ℝ) ≤ Fintype.card G := by exact_mod_cast hSize
  have hCard : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hReject : base.probability (fun p => ¬ good p) ≤ 1 / 2 := by
    unfold good
    push Not
    apply (base.probability_exists_le_sum _).trans
    simp only [base, QuartetTest.collision_probability, sum_const, card_univ, nsmul_eq_mul]
    rw [← div_eq_mul_one_div, div_le_iff₀ hCard]
    linarith
  have hAccept : 1 / 2 ≤ base.probability good := by
    rw [base.probability_not good] at hReject
    linarith
  have hPos : 0 < base.probability good := by linarith
  let law := (base.restrict good hPos).map Subtype.val
  refine ⟨law, ?_, ?_⟩
  · intro p hp
    change good p
    by_contra hNot
    have hZero : law.probability (fun q => q = p) = 0 := by
      rw [show law = (base.restrict good hPos).map Subtype.val from rfl, FiniteLaw.probability_map]
      unfold FiniteLaw.probability
      apply sum_eq_zero
      intro a _
      have hne : (a : G × G × G) ≠ p := fun h => hNot (h ▸ a.property)
      exact ite_eq_right hne
    rw [FiniteLaw.probability_atom] at hZero
    simp [hZero] at hp
  · intro f hf
    rw [show law = (base.restrict good hPos).map Subtype.val from rfl, FiniteLaw.expect_map]
    simp only [Function.comp_def]
    rw [restricted_expect_formula base good hPos f]
    calc
      _ ≤ base.expect f / base.probability good := by
        apply div_le_div_of_nonneg_right _ hPos.le
        apply base.expect_le
        intro p
        split_ifs <;> simp [hf p]
      _ ≤ 2 * base.expect f := by
        have hNonneg : 0 ≤ base.expect f := sum_nonneg fun p _ => mul_nonneg (base.nonnegative p) (hf p)
        rw [div_le_iff₀ hPos]
        nlinarith [mul_nonneg hNonneg (sub_nonneg.mpr hAccept)]

end HarmoniousTrees.Compact
