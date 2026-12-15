module

public import HarmoniousTrees.WeightedGreedyMoments

@[expose] public section

/-! Expected degree losses when a weighted random edge is erased. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.WeightedGreedy

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable section

private theorem State.average_edge_hits (A : State V) (x : Vertex V) (P : Edge V → Edge V → Prop)
    [DecidableRel P] :
    A.average (fun e => ∑ f, if f x.1 = x.2 ∧ P e f then A.weight f else 0) =
      (∑ f, if f x.1 = x.2 then A.weight f * (∑ e, if P e f then A.weight e else 0) else 0) / A.total := by
  unfold State.average
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  by_cases hf : f x.1 = x.2
  · simp only [hf, true_and, ite_true]
    apply sum_congr rfl
    intro e _
    split_ifs <;> ring
  · simp [hf]

private theorem State.average_codegree (A : State V) (x : Vertex V) (j : Fin 3) :
    A.average (fun e => A.codegree x (endpoint e j)) =
      (∑ f, if f x.1 = x.2 then A.weight f * A.degree (endpoint f j) else 0) / A.total := by
  have h : A.average (fun e => A.codegree x (endpoint e j)) =
      (∑ f, if f x.1 = x.2 then A.weight f * (∑ e, if f j = e j then A.weight e else 0) else 0) / A.total :=
    A.average_edge_hits x (fun e f => f j = e j)
  apply h.trans
  congr 1
  apply sum_congr rfl
  intro f _
  split_ifs
  · congr 1
    apply sum_congr rfl
    intro e _
    simp [eq_comm, endpoint]
  · rfl

private theorem State.average_doubleHit (A : State V) (x : Vertex V) :
    A.average (fun e => A.doubleHit e x) =
      (∑ f, if f x.1 = x.2 then A.weight f * A.codegree (endpoint f (x.1+1)) (endpoint f (x.1+2)) else 0) /
        A.total := by
  simp only [State.doubleHit, State.codegree, endpoint]
  have h := A.average_edge_hits x (fun e f => f (x.1+1) = e (x.1+1) ∧ f (x.1+2) = e (x.1+2))
  rw [h]
  congr 1
  apply sum_congr rfl
  intro f _
  split_ifs
  · congr 1
    apply sum_congr rfl
    intro e _
    simp [eq_comm]
  · rfl

private theorem State.aggregate_incidence (A : State V) (c : Vertex V → ℝ) (g : Vertex V → Edge V → ℝ) :
    (∑ x ∈ A.vertices, c x * ((∑ f, if f x.1 = x.2 then A.weight f * g x f else 0) / A.total)) =
      A.average (fun f => ∑ i, c (endpoint f i) * g (endpoint f i) f) := by
  simp_rw [← mul_div_assoc]
  rw [← sum_div, State.average]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  by_cases hf : 0 < A.weight f
  · let H (x : Vertex V) := c x * g x f
    have h := congrArg (fun z : ℝ => A.weight f * z) (A.sum_over_endpoints f (A.support f hf) H)
    rw [mul_sum, mul_sum] at h
    apply Eq.trans _ h
    apply sum_congr rfl
    intro x _
    simp only [H]
    split_ifs <;> ring
  · have hZero := le_antisymm (le_of_not_gt hf) (A.weight_nonneg f)
    simp [hZero]

def State.hitCorrection (A : State V) (c : Vertex V → ℝ) : ℝ :=
  A.average (fun e => ∑ i : Fin 3, c (endpoint e i) * A.codegree (endpoint e (i+1)) (endpoint e (i+2)))

/-- The expected single hits count the six ordered pairs of endpoints. The
overlap term corrects edges hit at both neighbours of the marked vertex. -/
theorem State.loss_balance (A : State V) (c : Vertex V → ℝ) :
    (∑ x ∈ A.vertices, c x * A.average (fun e => A.loss e x)) =
      6 * A.pairMean (fun x y => c x * A.degree y) - A.hitCorrection c := by
  have hLoss (x : Vertex V) : A.average (fun e => A.loss e x) =
      A.average (fun e => A.codegree x (endpoint e (x.1+1))) +
      A.average (fun e => A.codegree x (endpoint e (x.1+2))) - A.average (fun e => A.doubleHit e x) := by
    rw [show (fun e => A.loss e x) = (fun e => A.codegree x (endpoint e (x.1+1)) +
        A.codegree x (endpoint e (x.1+2)) - A.doubleHit e x) from funext (fun e => A.loss_formula e x),
      A.average_sub, A.average_add]
  simp_rw [hLoss, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, A.average_codegree, A.average_doubleHit]
  rw [A.aggregate_incidence c (fun x f => A.degree (endpoint f (x.1+1))),
    A.aggregate_incidence c (fun x f => A.degree (endpoint f (x.1+2))),
    A.aggregate_incidence c (fun x f => A.codegree (endpoint f (x.1+1)) (endpoint f (x.1+2)))]
  unfold State.hitCorrection State.pairMean
  rw [← A.average_add, ← A.average_smul]
  congr 2
  funext e
  simp only [← sum_add_distrib, endpoint]
  ring

theorem State.hitCorrection_nonneg (A : State V) (c : Vertex V → ℝ) (hc : ∀ x, 0 ≤ c x) :
    0 ≤ A.hitCorrection c := by
  unfold State.hitCorrection State.average
  exact div_nonneg (sum_nonneg (fun e _ => mul_nonneg (A.weight_nonneg e)
    (sum_nonneg (fun i _ => mul_nonneg (hc _) (A.codegree_nonneg _ _))))) A.total_nonneg

theorem State.hitCorrection_upper (A : State V) (c : Vertex V → ℝ) {r : ℝ}
    (hc : ∀ x, c x ≤ A.degree x)
    (hCodegree : ∀ x y : Vertex V, x.1 ≠ y.1 → A.codegree x y ≤ r) :
    A.hitCorrection c ≤ 3 * r * A.vertexMean A.degree := by
  unfold State.hitCorrection State.vertexMean
  rw [← A.average_smul]
  apply A.average_mono_support
  intro e _
  calc
    _ ≤ ∑ i : Fin 3, A.degree (endpoint e i) * r := by
      apply sum_le_sum
      intro i _
      have hNe : i+1 ≠ i+2 := by fin_cases i <;> decide
      exact mul_le_mul (hc _) (hCodegree _ _ hNe) (A.codegree_nonneg _ _) (A.degree_nonneg _)
    _ = _ := by rw [← sum_mul]; ring

theorem State.total_expected_loss_le (A : State V) :
    (∑ x ∈ A.vertices, A.average (fun e => A.loss e x)) ≤ 6 * A.vertexMean A.degree := by
  have h := A.loss_balance (fun _ => 1)
  simp only [one_mul, A.pairMean_snd] at h
  linarith [A.hitCorrection_nonneg (fun _ => 1) (fun _ => zero_le_one)]

end

end HarmoniousTrees.WeightedGreedy
