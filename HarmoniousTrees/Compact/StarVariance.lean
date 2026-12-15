module

public import HarmoniousTrees.FiniteExpectations
public import HarmoniousTrees.HallPaigeFanProbability

@[expose] public section

/-! Local dependence gives a square-root error for each star quota. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {Ω J : Type*} [Fintype Ω] [DecidableEq J]

def eventValue (E : Ω → Prop) (ω : Ω) : ℝ := if E ω then 1 else 0

private theorem expect_event_value (μ : FiniteLaw Ω) (E : Ω → Prop) :
    μ.expect (eventValue E) = μ.probability E := by
  unfold FiniteLaw.expect FiniteLaw.probability
  apply sum_congr rfl
  intro x _
  by_cases h : E x <;> simp [eventValue,h]

theorem expectation_le (μ : FiniteLaw Ω) {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    μ.expect f ≤ μ.expect g := by
  unfold FiniteLaw.expect
  exact sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonnegative x))

theorem expectation_sum (μ : FiniteLaw Ω) (S : Finset J) (f : J → Ω → ℝ) :
    μ.expect (fun x => ∑ j ∈ S, f j x) = ∑ j ∈ S, μ.expect (f j) := by
  unfold FiniteLaw.expect
  simp_rw [mul_sum]
  exact sum_comm

private theorem expect_abs_sq_le_expect_sq (μ : FiniteLaw Ω) (f : Ω → ℝ) :
    (μ.expect (fun x => |f x|))^2 ≤ μ.expect (fun x => (f x)^2) := by
  let t := μ.expect (fun x => |f x|)
  have h : 0 ≤ μ.expect (fun x => (|f x|-t)^2) := by
    have hh := expectation_le μ (f := fun _ => 0) (g := fun x => (|f x|-t)^2) (fun _ => sq_nonneg _)
    rwa [FiniteLaw.expect_const] at hh
  have hEq (x : Ω) : (|f x|-t)^2 = f x^2 - 2*t*|f x|+t^2 := by
    calc
      _ = |f x|^2 - 2*t*|f x|+t^2 := by ring
      _ = _ := by rw [sq_abs]
  simp_rw [hEq,FiniteLaw.expect_add,FiniteLaw.expect_sub,FiniteLaw.expect_mul_left,FiniteLaw.expect_const] at h
  change 0 ≤ μ.expect (fun x => f x^2)-2*t*t+t^2 at h
  nlinarith

theorem expected_local_count_error (μ : FiniteLaw Ω) (events : J → Ω → Prop) (S : Finset J)
    (near : J → Finset J) (D : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hMean : ∀ i ∈ S, μ.probability (events i)=p)
    (hNear : ∀ i ∈ S, (S ∩ near i).card ≤ D)
    (hIndependent : ∀ i ∈ S, ∀ j ∈ S, j ∉ near i →
      μ.probability (fun x => events i x ∧ events j x)=p*p) :
    μ.expect (fun x => |(∑ i ∈ S, eventValue (events i) x)-(S.card : ℝ)*p|) ≤
      Real.sqrt ((D : ℝ)*S.card) := by
  let g (i : J) (x : Ω) := eventValue (events i) x-p
  have hCentered (x : Ω) : (∑ i ∈ S, eventValue (events i) x)-(S.card : ℝ)*p =
      ∑ i ∈ S, g i x := by
    simp [g,sum_sub_distrib,nsmul_eq_mul]
  have hCov (i : J) (hi : i ∈ S) (j : J) (hj : j ∈ S) (hSep : j ∉ near i) :
      μ.expect (fun x => g i x*g j x) = 0 := by
    have hProd (x : Ω) : g i x*g j x =
        eventValue (fun y => events i y ∧ events j y) x -
          p*eventValue (events i) x - p*eventValue (events j) x + p*p := by
      have hMul : eventValue (events i) x*eventValue (events j) x =
          eventValue (fun y => events i y ∧ events j y) x := by
        by_cases h1 : events i x <;> by_cases h2 : events j x <;> simp [eventValue,h1,h2]
      dsimp only [g]
      rw [← hMul]
      ring
    simp_rw [hProd,FiniteLaw.expect_add,FiniteLaw.expect_sub,FiniteLaw.expect_mul_left,FiniteLaw.expect_const,
      expect_event_value,hMean _ hi,hMean _ hj,hIndependent _ hi _ hj hSep]
    ring
  have hCovBound (i j : J) : μ.expect (fun x => g i x*g j x) ≤ 1 := by
    have h := expectation_le μ (f := fun x => g i x*g j x) (g := fun _ => 1) (fun x => ?_)
    · rwa [FiniteLaw.expect_const] at h
    · have hG (i : J) : |g i x| ≤ 1 := by
        apply abs_le.mpr
        dsimp only [g,eventValue]
        split_ifs <;> constructor <;> linarith
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_one₀ (hG _) (abs_nonneg _) (hG _))
  have hVariance : μ.expect (fun x => (∑ i ∈ S, g i x)^2) ≤ (D : ℝ)*S.card := by
    simp_rw [pow_two,sum_mul,mul_sum,expectation_sum]
    calc
      _ ≤ ∑ i ∈ S, ∑ j ∈ S, (if j ∈ near i then (1 : ℝ) else 0) := by
        apply sum_le_sum
        intro i hi
        apply sum_le_sum
        intro j hj
        by_cases h : j ∈ near i
        · simpa only [if_pos h] using hCovBound i j
        · simp only [if_neg h,hCov i hi j hj h,le_refl]
      _ ≤ ∑ _i ∈ S, (D : ℝ) := by
        apply sum_le_sum
        intro i hi
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter]
        exact_mod_cast hNear i hi
      _ = _ := by simp [nsmul_eq_mul,mul_comm]
  simp_rw [hCentered]
  have hSquare := (expect_abs_sq_le_expect_sq μ (fun x => ∑ i ∈ S, g i x)).trans hVariance
  have hRoot := Real.sq_sqrt (show 0 ≤ (D : ℝ)*S.card by positivity)
  have ht : 0 ≤ μ.expect (fun x => |∑ i ∈ S, g i x|) := by
    have h := expectation_le μ (f := fun _ => 0) (g := fun x => |∑ i ∈ S, g i x|) (fun _ => abs_nonneg _)
    rwa [FiniteLaw.expect_const] at h
  nlinarith [Real.sqrt_nonneg ((D : ℝ)*S.card)]

end

end HarmoniousTrees.CompactDense
