module

public import HarmoniousTrees.Compact.MultisetGeometry
public import HarmoniousTrees.CyclicConvolution
public import HarmoniousTrees.WeightedGreedyPotential

@[expose] public section

/-! The Fourier bound on the initial potential of the multiset matching instance. -/

open Finset
open scoped BigOperators ZMod

namespace HarmoniousTrees.CompactDense

open WeightedGreedy CyclicConvolution

variable {n s : ℕ} [NeZero n]

noncomputable section

private theorem sum_neg (f : ZMod n → ℝ) : (∑ x, f (-x)) = ∑ x, f x :=
  Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ (fun _ => rfl)

private theorem sum_multiplicity_sq_le (w : Fin s → ZMod n) {r : ℕ} (hMultiplicity : ∀ x, multiplicity w x ≤ r) :
    (∑ x, (multiplicity w x : ℝ)^2) ≤ (r : ℝ)*s := by
  calc
    _ ≤ ∑ x, (r : ℝ) * multiplicity w x := by
      apply sum_le_sum
      intro x _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hMultiplicity x) (by positivity)
    _ = _ := by rw [← mul_sum, sum_multiplicity]

private theorem State.error_parts {A : State (Occurrence s (ZMod n))} (d : ℝ) :
    A.error d = ∑ i, ∑ x ∈ A.parts i, (A.degree (i,x)-d)^2 := by
  rw [State.error, State.vertices, sum_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  congr 1
  ext x
  simp

private theorem convolution_third (w : Fin s → ZMod n) (V : Finset (ZMod n)) (z : ZMod n) :
    (∑ i, indicator V (z-w i)) = convolution (fun x => (multiplicity w x : ℝ)) (indicator V) z :=
  (sum_multiplicity_weighted w (fun x => indicator V (z-x))).symm

private theorem convolution_second (w : Fin s → ZMod n) (C : Finset (ZMod n)) (y : ZMod n) :
    (∑ i, indicator C (w i+y)) = convolution (fun x => (multiplicity w (-x) : ℝ)) (indicator C) y := by
  rw [convolution, ← sum_multiplicity_weighted w (fun x => indicator C (x+y))]
  apply Fintype.sum_equiv (Equiv.neg (ZMod n))
  intro x
  change (multiplicity w x : ℝ)*indicator C (x+y) = (multiplicity w (- -x) : ℝ)*indicator C (y- -x)
  rw [neg_neg, sub_neg_eq_add, add_comm y]

private theorem convolution_first (V C : Finset (ZMod n)) (u : ZMod n) :
    (∑ y ∈ V, indicator C (u+y)) = convolution (indicator C) (fun x => indicator V (-x)) u := by
  rw [convolution]
  calc
    (∑ y ∈ V, indicator C (u+y)) = ∑ y : ZMod n, indicator C (u+y)*indicator V y := by
      change _ = ∑ y : ZMod n, indicator C (u+y) * (if y ∈ V then 1 else 0)
      simp_rw [mul_ite, mul_one, mul_zero]
      rw [← sum_filter]
      simp
    _ = _ := by
      apply Fintype.sum_equiv (Equiv.addLeft u)
      intro y
      change indicator C (u+y)*indicator V y = indicator C (u+y)*indicator V (-(u-(u+y)))
      congr 2
      abel

/-- The total squared degree error is bounded by the Fourier energy of the
two set parts, times the maximum multiplicity in the occurrence part. -/
theorem weightedState_error_le (w : Fin s → ZMod n) {V C : Finset (ZMod n)}
    (hV : V.card = s) (hC : C.card = s) {r : ℕ} (hMultiplicity : ∀ x, multiplicity w x ≤ r)
    {B : ℝ} (hFourV : ∀ k ≠ 0, ‖𝓕 (fun x => (indicator V x : ℂ)) k‖ ≤ B)
    (hFourC : ∀ k ≠ 0, ‖𝓕 (fun x => (indicator C x : ℂ)) k‖ ≤ B) :
    (weightedState w V C).error (targetDegree n s) ≤ 3*B^2*(r : ℝ)*(s : ℝ) := by
  let μ (x : ZMod n) := (multiplicity w x : ℝ)
  let f (x : ZMod n) := indicator V x
  let g (x : ZMod n) := indicator C x
  let D := targetDegree n s
  let E₀ := centeredConvolution g (fun x => f (-x))
  let E₁ := centeredConvolution (fun x => μ (-x)) g
  let E₂ := centeredConvolution μ f
  have hSumV : (∑ x, f x) = s := (sum_indicator V).trans (by rw [hV])
  have hSumC : (∑ x, g x) = s := (sum_indicator C).trans (by rw [hC])
  have hSumW : (∑ x, μ x) = s := sum_multiplicity w
  have hFor₀ (i : Fin s) : (weightedState w V C).degree (0, Sum.inl i)-D = E₀ (w i) := by
    rw [weightedState_degree_first, convolution_first]
    dsimp only [E₀, centeredConvolution]
    rw [hSumC, sum_neg f, hSumV]
    unfold D targetDegree
    ring
  have hFor₁ (y : ZMod n) (hy : y ∈ V) : (weightedState w V C).degree (1, Sum.inr y)-D = E₁ y := by
    rw [weightedState_degree_second w hy, convolution_second]
    dsimp only [E₁, centeredConvolution]
    rw [sum_neg μ, hSumW, hSumC]
    unfold D targetDegree
    ring
  have hFor₂ (z : ZMod n) (hz : z ∈ C) : (weightedState w V C).degree (2, Sum.inr z)-D = E₂ z := by
    rw [weightedState_degree_third w hz, convolution_third]
    dsimp only [E₂, centeredConvolution]
    rw [hSumW, hSumV]
    unfold D targetDegree
    ring
  have hEnergy₀ : (∑ x, (E₀ x)^2) ≤ B^2*s := by
    have hNeg : ∀ k ≠ 0, ‖𝓕 (fun x => (f (-x) : ℂ)) k‖ ≤ B := by
      intro k hk
      rw [show 𝓕 (fun x => (f (-x) : ℂ)) k = 𝓕 (fun x => (f x : ℂ)) (-k) from
        congrFun (ZMod.dft_comp_neg (fun x => (f x : ℂ))) k]
      exact hFourV _ (neg_ne_zero.mpr hk)
    have h := centered_convolution_energy_real g (fun x => f (-x)) hNeg
    rw [show (∑ x, (g x)^2) = s from (sum_indicator_sq C).trans (by rw [hC])] at h
    exact h
  have hEnergy₁ : (∑ x, (E₁ x)^2) ≤ B^2*((r : ℝ)*s) := by
    have h := centered_convolution_energy_real (fun x => μ (-x)) g hFourC
    rw [sum_neg (fun x => (μ x)^2)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (sum_multiplicity_sq_le w hMultiplicity) (sq_nonneg B))
  have hEnergy₂ : (∑ x, (E₂ x)^2) ≤ B^2*((r : ℝ)*s) :=
    (centered_convolution_energy_real μ f hFourV).trans
      (mul_le_mul_of_nonneg_left (sum_multiplicity_sq_le w hMultiplicity) (sq_nonneg B))
  have hOcc : (∑ i, (E₀ (w i))^2) ≤ B^2*((r : ℝ)*s) := by
    have hScale : (∑ x, (μ x)*(E₀ x)^2) ≤ (r : ℝ)*∑ x, (E₀ x)^2 := by
      rw [mul_sum]
      apply sum_le_sum
      intro x _
      have hμ : μ x ≤ (r : ℝ) := by dsimp only [μ]; exact_mod_cast hMultiplicity x
      exact mul_le_mul_of_nonneg_right hμ (sq_nonneg _)
    rw [← sum_multiplicity_weighted w (fun x => (E₀ x)^2)]
    exact hScale.trans ((mul_le_mul_of_nonneg_left hEnergy₀ (Nat.cast_nonneg r)).trans_eq (by ring))
  have hSet₁ := (sum_le_sum_of_subset_of_nonneg (f := fun x => (E₁ x)^2) (subset_univ V)
    (fun x _ _ => sq_nonneg _)).trans hEnergy₁
  have hSet₂ := (sum_le_sum_of_subset_of_nonneg (f := fun x => (E₂ x)^2) (subset_univ C)
    (fun x _ _ => sq_nonneg _)).trans hEnergy₂
  change (weightedState w V C).error D ≤ _
  rw [State.error_parts, Fin.sum_univ_three]
  change (∑ x ∈ (univ : Finset (Fin s)).image (Sum.inl : Fin s → Occurrence s (ZMod n)),
      ((weightedState w V C).degree (0,x)-D)^2) +
    (∑ x ∈ V.image (Sum.inr : ZMod n → Occurrence s (ZMod n)), ((weightedState w V C).degree (1,x)-D)^2) +
    (∑ x ∈ C.image (Sum.inr : ZMod n → Occurrence s (ZMod n)), ((weightedState w V C).degree (2,x)-D)^2) ≤ _
  rw [sum_image Sum.inl_injective.injOn, sum_image Sum.inr_injective.injOn, sum_image Sum.inr_injective.injOn]
  simp_rw [hFor₀]
  have hEq₁ : (∑ y ∈ V, ((weightedState w V C).degree (1,Sum.inr y)-D)^2) = ∑ y ∈ V, (E₁ y)^2 :=
    sum_congr rfl (fun y hy => by rw [hFor₁ y hy])
  have hEq₂ : (∑ z ∈ C, ((weightedState w V C).degree (2,Sum.inr z)-D)^2) = ∑ z ∈ C, (E₂ z)^2 :=
    sum_congr rfl (fun z hz => by rw [hFor₂ z hz])
  rw [hEq₁, hEq₂]
  calc
    _ ≤ B^2*((r : ℝ)*s) + B^2*((r : ℝ)*s) + B^2*((r : ℝ)*s) := add_le_add (add_le_add hOcc hSet₁) hSet₂
    _ = _ := by ring

end

end HarmoniousTrees.CompactDense
