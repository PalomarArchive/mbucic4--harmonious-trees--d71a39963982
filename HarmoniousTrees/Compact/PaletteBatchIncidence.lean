module

public import HarmoniousTrees.Compact.PalettePairTests

@[expose] public section

/-! Bound the weighted incidences between two batches of observations. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact

variable {n : ℕ} [NeZero n] {I E : Type*} [Fintype I] [Fintype E]

noncomputable def paletteBatchIncidences (w : I → ℝ)
    (test : I → E → ZMod n × ZMod n × ZMod n → Prop) (p : ZMod n × ZMod n × ZMod n) : ℝ :=
  weightedIncidences (fun q : I × E => w q.1) (fun q x => test q.1 q.2 x) p

theorem paletteBatchIncidences_mean_le (d : ZMod n) (S : Finset (ZMod n)) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (observe : I → E → PalettePairProbe n)
    (test : I → E → ZMod n × ZMod n × ZMod n → Prop)
    (hTest : ∀ i e p, test i e p → (observe i e).value d p ∈ S)
    (law : FiniteLaw (ZMod n × ZMod n × ZMod n))
    (hDom : ∀ f : ZMod n × ZMod n × ZMod n → ℝ, (∀ p, 0 ≤ f p) →
      law.expect f ≤ 2 * (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).expect f) :
    law.expect (paletteBatchIncidences w test) ≤
      (4 * S.card / n) * ((Fintype.card E : ℝ) * ∑ i, w i) := by
  classical
  have hProb (i : I) (e : E) : law.probability (test i e) ≤ 4 * S.card / n :=
    (law.probability_mono (hTest i e)).trans ((observe i e).probability_hit_le d S law hDom)
  refine (expect_weightedIncidences_le law (fun q : I × E => w q.1) (fun q p => test q.1 q.2 p)
    (fun _ => 4 * S.card / n) (fun q => hw q.1) (fun q => hProb q.1 q.2)).trans_eq ?_
  simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_sum, ← sum_mul]
  ring

omit [NeZero n] in
theorem paletteBatchIncidences_column_cap (w : I → ℝ) (M : ℝ) (hw : ∀ i, w i ≤ M)
    (test : I → E → ZMod n × ZMod n × ZMod n → Prop) (p : ZMod n × ZMod n × ZMod n)
    (B : ℕ) (hB : ∀ e, let _ := Classical.propDecidable
      ((univ : Finset I).filter (fun i => test i e p)).card ≤ B)
    (hM : 0 ≤ M) :
    paletteBatchIncidences w test p ≤ (Fintype.card E : ℝ) * B * M := by
  classical
  unfold paletteBatchIncidences weightedIncidences
  rw [Fintype.sum_prod_type, sum_comm]
  calc
    _ ≤ ∑ _e : E, (B : ℝ) * M := by
      apply sum_le_sum
      intro e _
      exact (weightedIncidences_le_card w (fun i p => test i e p) p M hw).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hB e) hM)
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]

omit [NeZero n] in
theorem paletteBatchIncidences_row_cap (w : I → ℝ) (M : ℝ) (hw : ∀ i, w i ≤ M)
    (test : I → E → ZMod n × ZMod n × ZMod n → Prop) (p : ZMod n × ZMod n × ZMod n)
    (B : ℕ) (hB : ∀ i, let _ := Classical.propDecidable
      ((univ : Finset E).filter (fun e => test i e p)).card ≤ B)
    (hM : 0 ≤ M) :
    paletteBatchIncidences w test p ≤ (Fintype.card I : ℝ) * B * M := by
  classical
  unfold paletteBatchIncidences weightedIncidences
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _i : I, (B : ℝ) * M := by
      apply sum_le_sum
      intro i _
      exact (weightedIncidences_le_card (fun _ : E => w i) (test i) p M (fun _ => hw i)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hB i) hM)
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]

end HarmoniousTrees.Compact
