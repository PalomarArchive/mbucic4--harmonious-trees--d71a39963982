module

public import HarmoniousTrees.Compact.ExactContraction

@[expose] public section

/-! Pointwise control of the simultaneous weight adjustments in the compact appendix. -/

open Finset
open scoped BigOperators ZMod

namespace HarmoniousTrees.CompactDense

open HallPaige WeightedGreedy

variable {n : ℕ} [NeZero n]

noncomputable section

theorem exactMean_abs_le (A : CyclicParts n) (w : CyclicEdge n → ℝ) {s : ℕ} (hs : 0 < s)
    (hCard : ∀ i, (A i).card = s) (d U : ℝ)
    (hU : ∀ i x, x ∈ A i → |exactError A w d i x| ≤ U) : |exactMean A w s d| ≤ U := by
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  apply le_of_mul_le_mul_left _ hsR
  rw [← abs_of_pos hsR, ← abs_mul, ← exactError_part_total A w hs hCard d 0]
  calc
    _ ≤ ∑ x ∈ A 0, |exactError A w d 0 x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ A 0, U := sum_le_sum (hU 0)
    _ = _ := by rw [sum_const, nsmul_eq_mul, hCard, abs_of_pos hsR]

theorem decreaseWeights_abs_change (A : CyclicParts n) (w : CyclicEdge n → ℝ) {s : ℕ} (hs : 0 < s)
    (hCard : ∀ i, (A i).card = s) {d : ℝ} (hd : 0 < d) {U : ℝ}
    (hU : ∀ i x, x ∈ A i → |exactError A w d i x| ≤ U)
    {e : CyclicEdge n} (he : e ∈ zeroSumEdges A) : |decreaseWeights A w s d e - w e| ≤ 5*U/d := by
  have hMean := exactMean_abs_le A w hs hCard d U hU
  have hSum : |∑ i, exactError A w d i (e i)| ≤ 3*U := by
    calc
      _ ≤ ∑ i, |exactError A w d i (e i)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 3, U := sum_le_sum (fun i _ => hU i _ ((mem_filter.1 he).2.2 i))
      _ = _ := by simp
  unfold decreaseWeights
  rw [sub_sub_cancel_left, abs_neg, abs_div, abs_of_pos hd]
  apply div_le_div_of_nonneg_right _ hd.le
  calc
    _ ≤ |∑ i, exactError A w d i (e i)| + |2*exactMean A w s d| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (∑ i, exactError A w d i (e i)) (-(2*exactMean A w s d))
    _ ≤ _ := by rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]; linarith

theorem exactError_decrease_abs (A : CyclicParts n) (w : CyclicEdge n → ℝ) {s : ℕ} (hs : 0 < s)
    (hCard : ∀ i, (A i).card = s) {d : ℝ} (hd : 0 < d) {U : ℝ} (hU0 : 0 ≤ U)
    (hDegree : ∀ i x, x ∈ A i → (zeroSumDegree A i x : ℝ) ≤ 2*d)
    (hU : ∀ i x, x ∈ A i → |exactError A w d i x| ≤ U)
    (i : Fin 3) (x : ZMod n) (hx : x ∈ A i) :
    |exactError A (decreaseWeights A w s d) d i x| ≤ 11*U := by
  let E := (zeroSumEdges A).filter (fun e => e i = x)
  have hDiff : exactError A (decreaseWeights A w s d) d i x - exactError A w d i x =
      ∑ e ∈ E, (decreaseWeights A w s d e - w e) := by
    simp only [exactError, hx, ite_true, sub_sub_sub_cancel_right, exactWeightedDegree, sum_sub_distrib, E]
  have hAbs : |∑ e ∈ E, (decreaseWeights A w s d e - w e)| ≤ 10*U := by
    calc
      _ ≤ ∑ e ∈ E, |decreaseWeights A w s d e - w e| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e ∈ E, 5*U/d := sum_le_sum (fun _ he =>
        decreaseWeights_abs_change A w hs hCard hd hU (mem_filter.1 he).1)
      _ = (E.card : ℝ)*(5*U/d) := by simp
      _ ≤ (2*d)*(5*U/d) := mul_le_mul_of_nonneg_right (hDegree i x hx) (by positivity)
      _ = _ := by field_simp [hd.ne']; ring
  calc
    _ = |(∑ e ∈ E, (decreaseWeights A w s d e - w e)) + exactError A w d i x| := by rw [← hDiff, sub_add_cancel]
    _ ≤ |∑ e ∈ E, (decreaseWeights A w s d e - w e)| + |exactError A w d i x| := abs_add_le _ _
    _ ≤ _ := by linarith [hU i x hx]

def adjustWeights (A : CyclicParts n) (s : ℕ) (d : ℝ) : ℕ → CyclicEdge n → ℝ
  | 0 => fun _ => 1
  | k+1 => decreaseWeights A (adjustWeights A s d k) s d

theorem adjustWeights_stability (A : CyclicParts n) {s : ℕ} (hs : 0 < s)
    (hCard : ∀ i, (A i).card = s) {d B : ℝ} (hd : 0 < d) (hB : 0 ≤ B) (hBd : B ≤ d)
    (hDegree : ∀ i x, x ∈ A i → |(zeroSumDegree A i x : ℝ)-d| ≤ B) (k : ℕ) :
    (∀ i x, x ∈ A i → |exactError A (adjustWeights A s d k) d i x| ≤ 11^k*B) ∧
    (∀ e ∈ zeroSumEdges A, |adjustWeights A s d k e - 1| ≤ 11^k*B/d) := by
  have hDegreeUpper (i : Fin 3) (x : ZMod n) (hx : x ∈ A i) : (zeroSumDegree A i x : ℝ) ≤ 2*d := by
    have h := (le_abs_self _).trans (hDegree i x hx)
    linarith
  induction k with
  | zero =>
    refine ⟨fun i x hx => ?_, fun e he => ?_⟩
    · simpa only [adjustWeights, pow_zero, one_mul, exactError, ite_eq_left hx, exactWeightedDegree_const_one] using hDegree i x hx
    · simp only [adjustWeights, sub_self, abs_zero]
      positivity
  | succ k ih =>
    let w := adjustWeights A s d k
    let U := (11 : ℝ)^k*B
    have hU : 0 ≤ U := by dsimp [U]; positivity
    refine ⟨fun i x hx => ?_, fun e he => ?_⟩
    · have h := exactError_decrease_abs A w hs hCard hd hU hDegreeUpper ih.1 i x hx
      simpa only [adjustWeights, pow_succ, U, w, mul_assoc, mul_left_comm] using h
    · have hStep := decreaseWeights_abs_change A w hs hCard hd ih.1 he
      have hOld := ih.2 e he
      change |decreaseWeights A w s d e - 1| ≤ _
      rw [show decreaseWeights A w s d e - 1 = (decreaseWeights A w s d e - w e) + (w e - 1) by ring]
      refine (abs_add_le _ _).trans ((add_le_add hStep hOld).trans ?_)
      rw [pow_succ]
      change 5*U/d + U/d ≤ ((11 : ℝ)^k*11*B)/d
      have hUdiv : 0 ≤ U/d := by positivity
      have hEq : ((11 : ℝ)^k*11*B)/d = 11*(U/d) := by dsimp [U]; ring
      rw [hEq, mul_div_assoc]
      linarith

theorem adjustWeights_energy (A : CyclicParts n) {s : ℕ} (hs : 0 < s) (hCard : ∀ i, (A i).card = s)
    {B : ℝ} (hDegree : ∀ i x, x ∈ A i → |(zeroSumDegree A i x : ℝ)-targetDegree n s| ≤ B)
    (hFour : ∀ i a, a ≠ 0 → ‖𝓕 (fun x => (indicator (A i) x : ℂ)) a‖ ≤ B) (k : ℕ) :
    let d := targetDegree n s
    adjustmentEnergy A (adjustWeights A s d k) d ≤ (9*(B/d)^2)^k*(3*(s : ℝ)*B^2) := by
  let d := targetDegree n s
  let q := 9*(B/d)^2
  change adjustmentEnergy A (adjustWeights A s d k) d ≤ q^k*(3*(s : ℝ)*B^2)
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, adjustWeights, adjustmentEnergy, partErrorEnergy]
    calc
      _ ≤ ∑ i : Fin 3, ∑ _x ∈ A i, B^2 := by
        apply sum_le_sum
        intro i _
        apply sum_le_sum
        intro x hx
        rw [exactError, ite_eq_left hx, exactWeightedDegree_const_one]
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hDegree i x hx) 2
      _ = _ := by simp [hCard]; ring
  | succ k ih =>
    rw [adjustWeights]
    have hStep := adjustmentEnergy_decrease A (adjustWeights A s d k) hs hCard hDegree hFour
    exact hStep.trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq (by rw [pow_succ]; ring))

end

end HarmoniousTrees.CompactDense
