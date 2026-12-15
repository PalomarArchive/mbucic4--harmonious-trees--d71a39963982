module

public import HarmoniousTrees.WeightedGreedyHypergraph
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

/-! Sampling moments of the degree-biased law of the compact greedy argument. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.WeightedGreedy

variable {V : Type*} [Fintype V]

noncomputable section

def State.average (A : State V) (f : Edge V → ℝ) : ℝ :=
  (∑ e, A.weight e * f e) / A.total

theorem State.total_nonneg (A : State V) : 0 ≤ A.total := sum_nonneg (fun e _ => A.weight_nonneg e)

theorem State.average_mono_support (A : State V) {f g : Edge V → ℝ}
    (h : ∀ e, 0 < A.weight e → f e ≤ g e) : A.average f ≤ A.average g := by
  apply div_le_div_of_nonneg_right _ A.total_nonneg
  apply sum_le_sum
  intro e _
  by_cases he : 0 < A.weight e
  · exact mul_le_mul_of_nonneg_left (h e he) he.le
  · have hZero := le_antisymm (le_of_not_gt he) (A.weight_nonneg e)
    simp [hZero]

theorem State.average_add (A : State V) (f g : Edge V → ℝ) :
    A.average (fun e => f e + g e) = A.average f + A.average g := by
  simp [State.average, mul_add, sum_add_distrib, add_div]

theorem State.average_sub (A : State V) (f g : Edge V → ℝ) :
    A.average (fun e => f e - g e) = A.average f - A.average g := by
  simp [State.average, mul_sub, sum_sub_distrib, sub_div]

theorem State.average_smul (A : State V) (c : ℝ) (f : Edge V → ℝ) :
    A.average (fun e => c * f e) = c * A.average f := by
  rw [State.average, State.average, ← mul_div_assoc, mul_sum]
  exact congrArg (· / A.total) (sum_congr rfl (fun _ _ => by ring))

theorem State.average_const (A : State V) (hTotal : A.total ≠ 0) (c : ℝ) :
    A.average (fun _ => c) = c := by
  rw [State.average, ← sum_mul, ← State.total, mul_comm, mul_div_cancel_right₀ _ hTotal]

theorem State.average_sum (A : State V) {I : Type*} (s : Finset I) (f : I → Edge V → ℝ) :
    A.average (fun e => ∑ i ∈ s, f i e) = ∑ i ∈ s, A.average (f i) := by
  simp only [State.average, mul_sum, sum_div]
  exact sum_comm

def State.vertexMean (A : State V) (f : Vertex V → ℝ) : ℝ :=
  A.average (fun e => (∑ i, f (endpoint e i)) / 3)

def State.pairMean (A : State V) (f : Vertex V → Vertex V → ℝ) : ℝ :=
  A.average (fun e => (∑ i : Fin 3, (f (endpoint e i) (endpoint e (i+1)) +
    f (endpoint e i) (endpoint e (i+2)))) / 6)

theorem State.pairMean_fst (A : State V) (f : Vertex V → ℝ) :
    A.pairMean (fun x _ => f x) = A.vertexMean f := by
  unfold State.pairMean State.vertexMean
  congr 1
  funext e
  rw [sum_add_distrib]
  ring

theorem State.pairMean_snd (A : State V) (f : Vertex V → ℝ) :
    A.pairMean (fun _ y => f y) = A.vertexMean f := by
  unfold State.pairMean State.vertexMean
  congr 1
  funext e
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  change (f (endpoint e 1) + f (endpoint e 2) + (f (endpoint e 2) + f (endpoint e 0)) +
    (f (endpoint e 0) + f (endpoint e 1))) / 6 = _
  ring

theorem State.vertexMean_eq [DecidableEq V] (A : State V) (f : Vertex V → ℝ) :
    A.vertexMean f = (∑ x ∈ A.vertices, A.degree x * f x) / (3 * A.total) := by
  unfold State.vertexMean State.average
  simp only [← mul_div_assoc, ← sum_div, ← A.sum_degree_mul, div_div]

theorem State.vertexMean_const (A : State V) (hTotal : A.total ≠ 0) (c : ℝ) :
    A.vertexMean (fun _ => c) = c := by
  have h : (fun _ : Edge V => (∑ _i : Fin 3, c) / 3) = (fun _ => c) := by
    funext e
    rw [Fin.sum_univ_three]
    ring
  exact (congrArg A.average h).trans (A.average_const hTotal c)

theorem State.pairMean_add (A : State V) (f g : Vertex V → Vertex V → ℝ) :
    A.pairMean (fun x y => f x y + g x y) = A.pairMean f + A.pairMean g := by
  unfold State.pairMean
  rw [← A.average_add]
  congr 1
  funext e
  simp only [Fin.sum_univ_three]
  ring

theorem State.pairMean_smul (A : State V) (c : ℝ) (f : Vertex V → Vertex V → ℝ) :
    A.pairMean (fun x y => c * f x y) = c * A.pairMean f := by
  unfold State.pairMean
  rw [← A.average_smul]
  congr 1
  funext e
  simp only [Fin.sum_univ_three]
  ring

theorem State.vertexMean_inv_le [DecidableEq V] (A : State V) (hTotal : 0 < A.total) :
    A.vertexMean (fun x => (A.degree x)⁻¹) ≤ (A.vertices.card : ℝ) / (3 * A.total) := by
  rw [A.vertexMean_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [show (A.vertices.card : ℝ) = ∑ _x ∈ A.vertices, (1 : ℝ) by simp]
  exact sum_le_sum (fun x _ => by
    by_cases hx : A.degree x = 0
    · simp [hx]
    · rw [mul_inv_cancel₀ hx])

private theorem degree_amgm {x y m : ℝ} (hx : 0 < x) (hy : 0 < y) (hm : 0 < m) :
    3 * m^2 ≤ x*y + m^3*x⁻¹ + m^3*y⁻¹ := by
  have h := Real.geom_mean_le_arith_mean3_weighted
    (w₁ := 1/3) (w₂ := 1/3) (w₃ := 1/3) (p₁ := x*y) (p₂ := m^3*x⁻¹) (p₃ := m^3*y⁻¹)
    (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity) (by positivity) (by norm_num)
  rw [← Real.mul_rpow (by positivity : 0 ≤ x*y) (by positivity : 0 ≤ m^3*x⁻¹),
      ← Real.mul_rpow (by positivity : 0 ≤ x*y*(m^3*x⁻¹)) (by positivity : 0 ≤ m^3*y⁻¹)] at h
  rw [show x*y*(m^3*x⁻¹)*(m^3*y⁻¹) = m^6 by field_simp] at h
  have hRoot : (m ^ (6 : ℕ)) ^ (1/3 : ℝ) = m^2 := by
    calc
      _ = (m ^ (6 : ℝ)) ^ (1/3 : ℝ) := by norm_num
      _ = m ^ ((6 : ℝ)*(1/3)) := (Real.rpow_mul hm.le _ _).symm
      _ = m ^ (2 : ℝ) := by norm_num
      _ = _ := by norm_num
  rw [hRoot] at h
  linarith

/-- The product of the degrees of two randomly ordered endpoints is at least the
square of the mean degree. Zero-weight samples do not contribute to the law. -/
theorem State.pair_degree_product_ge [DecidableEq V] (A : State V) (hTotal : 0 < A.total)
    {m : ℝ} (hm : 0 < m) (hmass : (A.vertices.card : ℝ) * m = 3 * A.total) :
    m^2 ≤ A.pairMean (fun x y => A.degree x * A.degree y) := by
  have hInv : A.vertexMean (fun x => (A.degree x)⁻¹) ≤ m⁻¹ := by
    have h := A.vertexMean_inv_le hTotal
    rw [← hmass, div_mul_eq_div_div, div_self, one_div] at h
    · exact h
    · intro h0
      simp [h0] at hmass
      linarith
  have hInvScaled := mul_le_mul_of_nonneg_left hInv (by positivity : 0 ≤ m^3)
  rw [show m^3*m⁻¹ = m^2 by field_simp] at hInvScaled
  have hPair : A.pairMean (fun _ _ => 3*m^2) ≤ A.pairMean (fun x y =>
      A.degree x*A.degree y + m^3*(A.degree x)⁻¹ + m^3*(A.degree y)⁻¹) := by
    unfold State.pairMean
    apply A.average_mono_support
    intro e he
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply sum_le_sum
    intro i _
    have h (j : Fin 3) : 0 < A.degree (endpoint e j) := he.trans_le (A.weight_le_degree e j)
    exact add_le_add (degree_amgm (h i) (h (i+1)) hm) (degree_amgm (h i) (h (i+2)) hm)
  rw [A.pairMean_fst (fun _ => 3*m^2), A.vertexMean_const hTotal.ne', A.pairMean_add, A.pairMean_add,
    A.pairMean_smul, A.pairMean_smul, A.pairMean_fst, A.pairMean_snd] at hPair
  linarith

end

end HarmoniousTrees.WeightedGreedy
