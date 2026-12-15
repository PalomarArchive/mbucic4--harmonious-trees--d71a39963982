module

public import HarmoniousTrees.WeightedGreedyLoss

@[expose] public section

/-! One step of the weighted greedy potential bound in the compact manuscript. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.WeightedGreedy

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable section

def targetDegree (n t : ℕ) : ℝ := (t : ℝ)^2 / n

def State.mean (A : State V) (t : ℕ) : ℝ := A.total / t

theorem State.error_nonneg (A : State V) (d : ℝ) : 0 ≤ A.error d :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem State.vertices_card_eq (A : State V) {t : ℕ} (hParts : ∀ i, (A.parts i).card = t) :
    A.vertices.card = 3*t := by simp [A.vertices_card, hParts]

omit [DecidableEq V] in
theorem State.mean_mass (A : State V) {t : ℕ} (ht : 0 < t) : (t : ℝ) * A.mean t = A.total := by
  rw [State.mean, mul_comm (t : ℝ), div_mul_cancel₀ _ (by exact_mod_cast ht.ne')]

theorem State.sum_degree_sub (A : State V) {t : ℕ} (ht : 0 < t) (hParts : ∀ i, (A.parts i).card = t)
    (d : ℝ) : (∑ x ∈ A.vertices, (A.degree x - d)) = 3*(t : ℝ)*(A.mean t - d) := by
  rw [sum_sub_distrib, A.sum_degree, sum_const, nsmul_eq_mul, A.vertices_card_eq hParts,
    Nat.cast_mul, Nat.cast_ofNat, ← A.mean_mass ht]
  ring

theorem State.error_decompose (A : State V) {t : ℕ} (ht : 0 < t) (hParts : ∀ i, (A.parts i).card = t)
    (d : ℝ) : A.error d = A.error (A.mean t) + 3*(t : ℝ)*(A.mean t - d)^2 := by
  have hPoint (x : Vertex V) : (A.degree x - d)^2 = (A.degree x - A.mean t)^2 +
      (2*(A.mean t - d)) * (A.degree x - A.mean t) + (A.mean t - d)^2 := by ring
  simp_rw [State.error, hPoint, sum_add_distrib, ← mul_sum]
  rw [A.sum_degree_sub ht hParts, sub_self, mul_zero, mul_zero, add_zero,
    sum_const, nsmul_eq_mul, A.vertices_card_eq hParts, Nat.cast_mul, Nat.cast_ofNat]

theorem State.mean_bounds (A : State V) {t : ℕ} (ht : 0 < t) (hParts : ∀ i, (A.parts i).card = t)
    {d : ℝ} (hd : 0 < d) (hError : A.error d ≤ (t : ℝ)*d^2/2) :
    d/2 ≤ A.mean t ∧ A.mean t ≤ 2*d ∧ A.error (A.mean t) ≤ A.error d := by
  have htReal : 0 < (t : ℝ) := by exact_mod_cast ht
  have hD := A.error_decompose ht hParts d
  have hSq : 3*(t : ℝ)*(A.mean t-d)^2 ≤ (t : ℝ)*(d^2/2) := by
    linarith [A.error_nonneg (A.mean t)]
  have hCancel : 3*(A.mean t-d)^2 ≤ d^2/2 :=
    le_of_mul_le_mul_left (by simpa only [mul_assoc, mul_left_comm] using hSq) htReal
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (A.mean t-d/2)]
  · nlinarith [sq_nonneg (A.mean t-2*d)]
  · rw [hD]
    exact le_add_of_nonneg_right (by positivity)

theorem State.vertexMean_degree (A : State V) {t : ℕ} (ht : 0 < t) (hParts : ∀ i, (A.parts i).card = t)
    (hm : 0 < A.mean t) :
    A.vertexMean A.degree = A.mean t + A.error (A.mean t) / (3*(t : ℝ)*A.mean t) := by
  rw [A.vertexMean_eq]
  simp_rw [← pow_two]
  rw [show (∑ x ∈ A.vertices, A.degree x ^ 2) = A.error 0 by simp [State.error]]
  rw [A.error_decompose ht hParts, sub_zero, add_div, ← A.mean_mass ht]
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp [ht', hm.ne']; ring

omit [DecidableEq V] in
private theorem State.average_square_shift (A : State V) (hTotal : 0 < A.total)
    (c l : ℝ) (f : Edge V → ℝ) :
    A.average (fun e => (c + l - f e)^2) =
      c^2 + (2*l)*c - 2*c*A.average f + A.average (fun e => (l - f e)^2) := by
  rw [show (fun e => (c + l - f e)^2) = (fun e => (c^2 + (2*l)*c) - (2*c)*f e + (l-f e)^2)
    from funext (fun e => by ring), A.average_add, A.average_sub, A.average_const hTotal.ne', A.average_smul]

theorem State.average_erase_error_le (A : State V) (hTotal : 0 < A.total) (d l : ℝ) :
    A.average (fun e => (A.erase e).error (d - l)) ≤ A.error d +
      (2*l)*(∑ x ∈ A.vertices, (A.degree x-d)) -
      2*(∑ x ∈ A.vertices, (A.degree x-d) * A.average (fun e => A.loss e x)) +
      (∑ x ∈ A.vertices, A.average (fun e => (l - A.loss e x)^2)) := by
  have hPoint (e : Edge V) : (A.erase e).error (d-l) ≤ ∑ x ∈ A.vertices, (A.degree x-d + l - A.loss e x)^2 := by
    calc
      _ = ∑ x ∈ (A.erase e).vertices, (A.degree x-d + l - A.loss e x)^2 := by
        apply sum_congr rfl
        intro x hx
        rw [A.erase_degree e hx]
        ring
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (A.erase_vertices_subset e) (fun x _ _ => sq_nonneg _)
  apply (A.average_mono_support (fun e _ => hPoint e)).trans_eq
  rw [A.average_sum]
  simp_rw [A.average_square_shift hTotal]
  rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  have hLinear : (∑ x ∈ A.vertices, 2 * (A.degree x-d) * A.average (fun e => A.loss e x)) =
      2*(∑ x ∈ A.vertices, (A.degree x-d) * A.average (fun e => A.loss e x)) := by
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [hLinear]
  rfl

theorem State.average_loss_square_le (A : State V) (hTotal : 0 < A.total) {l r : ℝ}
    (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hCodegree : ∀ x y : Vertex V, x.1 ≠ y.1 → A.codegree x y ≤ r) :
    (∑ x ∈ A.vertices, A.average (fun e => (l - A.loss e x)^2)) ≤
      (A.vertices.card : ℝ)*l^2 + 12*r*A.vertexMean A.degree := by
  have hPoint (x : Vertex V) :
      A.average (fun e => (l-A.loss e x)^2) ≤ l^2+(2*r)*A.average (fun e => A.loss e x) := by
    rw [← A.average_const hTotal.ne' (l^2), ← A.average_smul, ← A.average_add]
    apply A.average_mono_support
    intro e _
    have hL := A.loss_nonneg e x
    have hMax := A.loss_le e x hCodegree
    nlinarith [mul_nonneg hl hL, mul_nonneg hL (sub_nonneg.2 hMax)]
  calc
    _ ≤ ∑ x ∈ A.vertices, (l^2+(2*r)*A.average (fun e => A.loss e x)) := sum_le_sum (fun x _ => hPoint x)
    _ = (A.vertices.card : ℝ)*l^2 + (2*r)*(∑ x ∈ A.vertices, A.average (fun e => A.loss e x)) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left A.total_expected_loss_le (by positivity : 0 ≤ 2*r)
      linarith

theorem State.average_pair_centered (A : State V) (d : ℝ) :
    A.pairMean (fun x y => (A.degree x-d)*A.degree y) =
      A.pairMean (fun x y => A.degree x*A.degree y) - d*A.vertexMean A.degree := by
  apply eq_sub_iff_add_eq.2
  rw [← A.pairMean_snd A.degree, ← A.pairMean_smul, ← A.pairMean_add]
  exact congrArg A.pairMean (funext (fun _ => funext (fun _ => by ring)))

omit [DecidableEq V] in
theorem State.exists_supported_le_average (A : State V) (hTotal : 0 < A.total) (f : Edge V → ℝ) :
    ∃ e, 0 < A.weight e ∧ f e ≤ A.average f := by
  classical
  let E := univ.filter (fun e => 0 < A.weight e)
  have hNonempty : E.Nonempty := by
    by_contra hn
    have hZero (e : Edge V) : A.weight e = 0 := by
      refine le_antisymm (le_of_not_gt (fun he => hn ⟨e, mem_filter.2 ⟨mem_univ _, he⟩⟩)) (A.weight_nonneg e)
    simp [State.total, hZero] at hTotal
  obtain ⟨e, he, hMin⟩ := exists_min_image E f hNonempty
  refine ⟨e, (mem_filter.1 he).2, ?_⟩
  rw [← A.average_const hTotal.ne' (f e)]
  exact A.average_mono_support (fun e' he' => hMin e' (mem_filter.2 ⟨mem_univ _, he'⟩))

theorem targetDegree_drop {n t : ℕ} (ht : 0 < t) :
    targetDegree n t - targetDegree n (t-1) = (2*(t : ℝ)-1)/n := by
  unfold targetDegree
  rw [Nat.cast_sub ht, Nat.cast_one]
  ring

/-- The quantitative weighted greedy step. The term from the exact drop
`(2t-1)/n` is included in the absolute constant. -/
theorem State.greedy_step (A : State V) {n t : ℕ} (ht : 0 < t) (hTN : t ≤ n)
    (hParts : ∀ i, (A.parts i).card = t) {r : ℝ} (hr : 1 ≤ r)
    (hCodegree : ∀ x y : Vertex V, x.1 ≠ y.1 → A.codegree x y ≤ r)
    (hError : A.error (targetDegree n t) ≤ (t : ℝ)*(targetDegree n t)^2/2) :
    ∃ e, 0 < A.weight e ∧ (A.erase e).error (targetDegree n (t-1)) ≤
      (1+8/(t : ℝ))*A.error (targetDegree n t) + 100*r*targetDegree n t := by
  let d := targetDegree n t
  let l := d-targetDegree n (t-1)
  let m := A.mean t
  let variance := A.error m
  let c (x : Vertex V) := A.degree x-d
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  have hnR : 0 < (n : ℝ) := by exact_mod_cast ht.trans_le hTN
  have hRatio : (t : ℝ)/(n : ℝ) ≤ 1 := (div_le_one hnR).2 (by exact_mod_cast hTN)
  have hT1 : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have hd : 0 < d := by dsimp [d, targetDegree]; positivity
  obtain ⟨hmL, hmU, hVariance⟩ := A.mean_bounds ht hParts hd hError
  have hm : 0 < m := by dsimp [m]; linarith
  have hMass : (t : ℝ)*m = A.total := A.mean_mass ht
  have hTotal : 0 < A.total := hMass ▸ mul_pos htR hm
  have hlEq : l = (2*(t : ℝ)-1)/n := targetDegree_drop ht
  have hl : 0 ≤ l := by rw [hlEq]; exact div_nonneg (by linarith) hnR.le
  have hlU : l ≤ 2*(t : ℝ)/n := by rw [hlEq]; exact div_le_div_of_nonneg_right (by linarith) hnR.le
  have hLd : (3*(t : ℝ))*l^2 ≤ 12*d := by
    calc
      _ ≤ (3*(t : ℝ))*(2*(t : ℝ)/n)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hlU 2) (by positivity)
      _ = 12*d*((t : ℝ)/n) := by dsimp only [d, targetDegree]; ring
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hRatio (show 0 ≤ 12*d by positivity)
  have hDExpectation : A.vertexMean A.degree = m + variance / (3*(t : ℝ)*m) := A.vertexMean_degree ht hParts hm
  have hDegAvg : A.vertexMean A.degree ≤ 7*d/3 := by
    have hErr : variance ≤ (t : ℝ)*d^2/2 := hVariance.trans hError
    have hML : d/2 ≤ m := hmL
    have hMU : m ≤ 2*d := hmU
    have hVScale : variance / (3*(t : ℝ)*m) ≤ d/3 := by
      apply (div_le_iff₀ (by positivity)).2
      have h := mul_le_mul_of_nonneg_left hML (show 0 ≤ (t : ℝ)*d by positivity)
      linarith
    linarith
  have hMass3 : (A.vertices.card : ℝ)*m = 3*A.total := by
    rw [A.vertices_card_eq hParts, Nat.cast_mul, Nat.cast_ofNat, mul_assoc, hMass]
  have hProduct := A.pair_degree_product_ge hTotal hm hMass3
  have hPair : m^2 - d*A.vertexMean A.degree ≤ A.pairMean (fun x y => c x*A.degree y) := by
    rw [show (fun x y => c x*A.degree y) = (fun x y => (A.degree x-d)*A.degree y) from rfl,
      A.average_pair_centered]
    exact sub_le_sub_right hProduct _
  have hCorr := A.hitCorrection_upper c (fun x => sub_le_self _ hd.le) hCodegree
  have hSquare := A.average_loss_square_le hTotal hl (by linarith : 0 ≤ r) hCodegree
  rw [A.vertices_card_eq hParts, Nat.cast_mul, Nat.cast_ofNat] at hSquare
  have hA := A.average_erase_error_le hTotal d l
  rw [A.sum_degree_sub ht hParts, A.loss_balance c, show d-l = targetDegree n (t-1) by dsimp [l]; ring] at hA
  have hLoss : A.average (fun e => (A.erase e).error (targetDegree n (t-1))) ≤
      A.error d + 6*(t : ℝ)*l*(m-d) - 12*(m^2-d*A.vertexMean A.degree) + 12*d + 18*r*A.vertexMean A.degree := by
    change A.average (fun e => (A.erase e).error (targetDegree n (t-1))) ≤ _ at hA
    linarith
  have hCancel : 6*(t : ℝ)*l*(m-d) - 12*(m^2-d*A.vertexMean A.degree) =
      -12*(m-d)^2 + (4*d/((t : ℝ)*m))*variance + (6*(t : ℝ)/n)*(d-m) := by
    rw [hlEq, hDExpectation]
    dsimp only [d, targetDegree]
    field_simp [hnR.ne', htR.ne', hm.ne']; ring
  have hVScale : (4*d/((t : ℝ)*m))*variance ≤ (8/(t : ℝ))*A.error d := by
    have hCoeff : (4*d/((t : ℝ)*m)) ≤ 8/(t : ℝ) := by
      rw [mul_comm (t : ℝ) m, div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ hm).2 (by change d/2 ≤ m at hmL; linarith)) htR.le
    exact mul_le_mul hCoeff hVariance (A.error_nonneg m) (by positivity)
  have hRemainder : (6*(t : ℝ)/n)*(d-m) ≤ 6*d := by
    have hCoeff : 6*(t : ℝ)/n ≤ 6 := by rw [mul_div_assoc]; linarith
    exact (mul_le_mul_of_nonneg_left (sub_le_self d hm.le) (by positivity)).trans
      (by simpa only [mul_comm d] using mul_le_mul_of_nonneg_right hCoeff hd.le)
  have hLoss' : A.average (fun e => (A.erase e).error (targetDegree n (t-1))) ≤
      (1+8/(t : ℝ))*A.error d + 100*r*d := by
    have hFull := hLoss
    rw [show A.error d + 6*(t : ℝ)*l*(m-d) - 12*(m^2-d*A.vertexMean A.degree) =
      A.error d + (6*(t : ℝ)*l*(m-d) - 12*(m^2-d*A.vertexMean A.degree)) by ring, hCancel] at hFull
    have hDeg := mul_le_mul_of_nonneg_left hDegAvg (show 0 ≤ 18*r by positivity)
    nlinarith [sq_nonneg (m-d), mul_le_mul_of_nonneg_right hr hd.le]
  obtain ⟨e, he, heAvg⟩ := A.exists_supported_le_average hTotal (fun e => (A.erase e).error (targetDegree n (t-1)))
  exact ⟨e, he, heAvg.trans hLoss'⟩

end

end HarmoniousTrees.WeightedGreedy
