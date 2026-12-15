module

public import HarmoniousTrees.Compact.ExactWeightGeometry

@[expose] public section

/-! The appendix's simultaneous correction of all zero-sum edge weights. -/

open Finset
open scoped BigOperators ZMod

namespace HarmoniousTrees.CompactDense

open HallPaige CyclicConvolution WeightedGreedy

variable {n : ℕ} [NeZero n]

noncomputable section

def partErrorEnergy (A : CyclicParts n) (u : Fin 3 → ZMod n → ℝ) (i : Fin 3) : ℝ :=
  ∑ x ∈ A i, (u i x)^2

def adjustmentEnergy (A : CyclicParts n) (w : CyclicEdge n → ℝ) (d : ℝ) : ℝ :=
  ∑ i, partErrorEnergy A (exactError A w d) i

private theorem exactError_off_part (A : CyclicParts n) (w : CyclicEdge n → ℝ) (d : ℝ) {i : Fin 3} {x : ZMod n}
    (hx : x ∉ A i) : exactError A w d i x = 0 := by simp [exactError, hx]

private theorem sum_error_all (A : CyclicParts n) (w : CyclicEdge n → ℝ) (d : ℝ) (j : Fin 3) :
    (∑ y, exactError A w d j y) = ∑ y ∈ A j, exactError A w d j y :=
  (sum_subset (subset_univ _) (fun _ _ hy => exactError_off_part A w d hy)).symm

theorem centered_neighbour_term (A : CyclicParts n) (w : CyclicEdge n → ℝ) {s : ℕ} (hs : 0 < s)
    (hCard : ∀ i, (A i).card = s) (j k : Fin 3) (x : ZMod n) :
    let d := targetDegree n s
    centeredConvolution (exactError A w d j) (indicator (A k)) (-x) =
      (∑ y ∈ A j, if -x-y ∈ A k then exactError A w d j y else 0) - d*exactMean A w s d := by
  let d := targetDegree n s
  let u := exactError A w d
  have hTerms : convolution (u j) (indicator (A k)) (-x) =
      ∑ y ∈ A j, if -x-y ∈ A k then u j y else 0 := by
    unfold convolution
    refine (sum_subset (subset_univ (A j)) (fun y _ hy => ?_)).symm.trans ?_
    · rw [show u j y = 0 from exactError_off_part A w d hy, zero_mul]
    · exact sum_congr rfl (fun y _ => by unfold indicator; split_ifs <;> simp)
  change centeredConvolution (u j) (indicator (A k)) (-x) = _
  rw [centeredConvolution, hTerms, sum_indicator, hCard]
  have hMean : ∑ y, u j y = (s : ℝ)*exactMean A w s d :=
    (sum_error_all A w d j).trans (exactError_part_total A w hs hCard d j)
  rw [hMean]
  change _ = (∑ y ∈ A j, if -x-y ∈ A k then u j y else 0) - d*exactMean A w s d
  unfold d targetDegree
  ring

/-- In each other part the degree update uses a centred convolution. -/
theorem exactError_decrease (A : CyclicParts n) (w : CyclicEdge n → ℝ) {s : ℕ} (hs : 0 < s)
    (hCard : ∀ i, (A i).card = s) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {x : ZMod n} (hx : x ∈ A i) :
    let d := targetDegree n s
    let u := exactError A w d
    let m := exactMean A w s d
    exactError A (decreaseWeights A w s d) d i x =
      (1-(zeroSumDegree A i x : ℝ)/d)*(u i x-2*m) -
      (centeredConvolution (u j) (indicator (A k)) (-x) + centeredConvolution (u k) (indicator (A j)) (-x))/d := by
  let d := targetDegree n s
  let u := exactError A w d
  let m := exactMean A w s d
  let Nj := ∑ y ∈ A j, if -x-y ∈ A k then u j y else 0
  let Nk := ∑ y ∈ A k, if -x-y ∈ A j then u k y else 0
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hd : 0 < d := by dsimp [d,targetDegree]; positivity
  have hJ : centeredConvolution (u j) (indicator (A k)) (-x) = Nj - d*m :=
    centered_neighbour_term A w hs hCard j k x
  have hK : centeredConvolution (u k) (indicator (A j)) (-x) = Nk - d*m :=
    centered_neighbour_term A w hs hCard k j x
  change exactError A (decreaseWeights A w s d) d i x = _
  rw [exactError, ite_eq_left hx, exactWeightedDegree_decrease A w s d hij hik hjk hx, hJ, hK]
  change exactWeightedDegree A w i x - ((zeroSumDegree A i x : ℝ)*(u i x-2*m)+Nj+Nk)/d-d =
    (1-(zeroSumDegree A i x : ℝ)/d)*(u i x-2*m) - ((Nj-d*m)+(Nk-d*m))/d
  have hU : exactWeightedDegree A w i x - d = u i x := by simp [u, exactError,hx]
  rw [sub_right_comm (exactWeightedDegree A w i x), hU]
  field_simp [hd.ne']; ring

private theorem reflected_energy (A : CyclicParts n) (w : CyclicEdge n → ℝ) {s : ℕ} (hs : 0 < s)
    (hCard : ∀ i, (A i).card = s) (d : ℝ) (i : Fin 3) :
    (∑ x ∈ A i, (exactError A w d i x - 2*exactMean A w s d)^2) =
      partErrorEnergy A (exactError A w d) i := by
  let u := exactError A w d
  let m := exactMean A w s d
  have hPt (x : ZMod n) : (u i x-2*m)^2 = (u i x)^2 - (4*m)*u i x + 4*m^2 := by ring
  change (∑ x ∈ A i, (u i x - 2*m)^2) = _
  simp_rw [hPt, sum_add_distrib, sum_sub_distrib]
  rw [← mul_sum, exactError_part_total A w hs hCard, sum_const,nsmul_eq_mul,hCard]
  unfold partErrorEnergy
  ring

private theorem neighbour_energy_le (A : CyclicParts n) (w : CyclicEdge n → ℝ) (d : ℝ) (i j k : Fin 3)
    {B : ℝ} (hFour : ∀ a ≠ 0, ‖𝓕 (fun x => (indicator (A k) x : ℂ)) a‖ ≤ B) :
    (∑ x ∈ A i, (centeredConvolution (exactError A w d j) (indicator (A k)) (-x))^2) ≤
      B^2*partErrorEnergy A (exactError A w d) j := by
  let f := centeredConvolution (exactError A w d j) (indicator (A k))
  calc
    _ ≤ ∑ x, (f (-x))^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = ∑ x, (f x)^2 := Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ (fun _ => rfl)
    _ ≤ _ := by
      unfold partErrorEnergy
      have h := centered_convolution_energy_real (exactError A w d j) (indicator (A k)) hFour
      rw [← sum_subset (subset_univ (A j)) (f := fun x => (exactError A w d j x)^2)
        (fun x _ hx => by rw [exactError_off_part A w d hx]; norm_num)] at h
      exact h

private theorem scale_part_energy (A : CyclicParts n) (w : CyclicEdge n → ℝ) {s : ℕ} (hs : 0 < s)
    (hCard : ∀ i, (A i).card = s) {B : ℝ}
    (hDegree : ∀ i x, x ∈ A i → |(zeroSumDegree A i x : ℝ)-targetDegree n s| ≤ B)
    (hFour : ∀ i a, a ≠ 0 → ‖𝓕 (fun x => (indicator (A i) x : ℂ)) a‖ ≤ B)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let d := targetDegree n s
    let u := exactError A w d
    partErrorEnergy A (exactError A (decreaseWeights A w s d) d) i ≤
      3*(B/d)^2*(partErrorEnergy A u i + partErrorEnergy A u j + partErrorEnergy A u k) := by
  let d := targetDegree n s
  let u := exactError A w d
  let m := exactMean A w s d
  let J (x : ZMod n) := centeredConvolution (u j) (indicator (A k)) (-x)
  let K (x : ZMod n) := centeredConvolution (u k) (indicator (A j)) (-x)
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hd : 0 < d := by dsimp [d,targetDegree]; positivity
  let factor := (B/d)^2
  have hCoeff (x : ZMod n) (hx : x ∈ A i) : (1-(zeroSumDegree A i x : ℝ)/d)^2 ≤ factor := by
    have hRep : 1-(zeroSumDegree A i x : ℝ)/d = -(zeroSumDegree A i x-d)/d := by field_simp; ring
    rw [hRep]
    have hAbs : |-(zeroSumDegree A i x-d)/d| ≤ B/d := by
      rw [abs_div, abs_neg, abs_of_pos hd]
      exact div_le_div_of_nonneg_right (hDegree i x hx) hd.le
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hAbs 2
  have hPt (x : ZMod n) (hx : x ∈ A i) : (exactError A (decreaseWeights A w s d) d i x)^2 ≤
      3*(factor*(u i x-2*m)^2 + (J x)^2/(d^2) + (K x)^2/(d^2)) := by
    rw [exactError_decrease A w hs hCard hij hik hjk hx]
    change ((1-(zeroSumDegree A i x : ℝ)/d)*(u i x-2*m)-(J x+K x)/d)^2 ≤ _
    let a := (1-(zeroSumDegree A i x : ℝ)/d)*(u i x-2*m)
    let b := J x/d
    let c := K x/d
    rw [show (J x+K x)/d = b+c from add_div _ _ _]
    have hMain : (a-(b+c))^2 ≤ 3*(a^2+b^2+c^2) := by
      nlinarith [sq_nonneg (a+b), sq_nonneg (a+c), sq_nonneg (b-c)]
    refine hMain.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [show a^2 = (1-(zeroSumDegree A i x : ℝ)/d)^2*(u i x-2*m)^2 from mul_pow _ _ _,
      show b^2 = (J x)^2/(d^2) from div_pow _ _ _, show c^2 = (K x)^2/(d^2) from div_pow _ _ _]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (hCoeff x hx) (sq_nonneg _)) le_rfl) le_rfl
  have hJ : (∑ x ∈ A i, (J x)^2/(d^2)) ≤ factor*partErrorEnergy A u j := by
    rw [← sum_div, show factor*partErrorEnergy A u j = (B^2*partErrorEnergy A u j)/(d^2) by
      dsimp only [factor]; rw [div_pow]; ring]
    exact div_le_div_of_nonneg_right (neighbour_energy_le A w d i j k (hFour k)) (sq_nonneg _)
  have hK : (∑ x ∈ A i, (K x)^2/(d^2)) ≤ factor*partErrorEnergy A u k := by
    rw [← sum_div, show factor*partErrorEnergy A u k = (B^2*partErrorEnergy A u k)/(d^2) by
      dsimp only [factor]; rw [div_pow]; ring]
    exact div_le_div_of_nonneg_right (neighbour_energy_le A w d i k j (hFour j)) (sq_nonneg _)
  change partErrorEnergy A (exactError A (decreaseWeights A w s d) d) i ≤ _
  calc
    _ ≤ ∑ x ∈ A i, 3*(factor*(u i x-2*m)^2 + (J x)^2/(d^2) + (K x)^2/(d^2)) := sum_le_sum hPt
    _ = 3*(factor * (∑ x ∈ A i, (u i x-2*m)^2) + (∑ x ∈ A i, (J x)^2/(d^2)) +
      ∑ x ∈ A i, (K x)^2/(d^2)) := by rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum]
    _ ≤ 3*(factor*partErrorEnergy A u i + factor*partErrorEnergy A u j + factor*partErrorEnergy A u k) := by
      rw [reflected_energy A w hs hCard d i]
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hJ) hK) (by norm_num)
    _ = _ := by dsimp only [factor]; ring

/-- A simultaneous update contracts the squared weighted degree error by at
most `9*(B/d)^2` when the degree and Fourier errors are bounded by `B`. -/
theorem adjustmentEnergy_decrease (A : CyclicParts n) (w : CyclicEdge n → ℝ) {s : ℕ} (hs : 0 < s)
    (hCard : ∀ i, (A i).card = s) {B : ℝ}
    (hDegree : ∀ i x, x ∈ A i → |(zeroSumDegree A i x : ℝ)-targetDegree n s| ≤ B)
    (hFour : ∀ i a, a ≠ 0 → ‖𝓕 (fun x => (indicator (A i) x : ℂ)) a‖ ≤ B) :
    let d := targetDegree n s
    adjustmentEnergy A (decreaseWeights A w s d) d ≤ (9*(B/d)^2)*adjustmentEnergy A w d := by
  let d := targetDegree n s
  let u := exactError A w d
  let factor := (B/d)^2
  have part (i : Fin 3) : partErrorEnergy A (exactError A (decreaseWeights A w s d) d) i ≤
      3*factor*adjustmentEnergy A w d := by
    have hP := scale_part_energy A w hs hCard hDegree hFour (i := i) (j := i+1) (k := i+2)
      (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    have hSum : partErrorEnergy A u i + partErrorEnergy A u (i+1) + partErrorEnergy A u (i+2) =
        adjustmentEnergy A w d := by
      unfold adjustmentEnergy
      rw [Fin.sum_univ_three]
      fin_cases i
      · rfl
      · change partErrorEnergy A u 1 + partErrorEnergy A u 2 + partErrorEnergy A u 0 =
          partErrorEnergy A u 0 + partErrorEnergy A u 1 + partErrorEnergy A u 2
        ring
      · change partErrorEnergy A u 2 + partErrorEnergy A u 0 + partErrorEnergy A u 1 =
          partErrorEnergy A u 0 + partErrorEnergy A u 1 + partErrorEnergy A u 2
        ring
    exact hP.trans_eq (congrArg (fun z => 3*factor*z) hSum)
  change adjustmentEnergy A (decreaseWeights A w s d) d ≤ _
  unfold adjustmentEnergy at ⊢
  calc
    _ ≤ ∑ _i : Fin 3, (3*factor*adjustmentEnergy A w d) := sum_le_sum (fun i _ => part i)
    _ = _ := by simp [Fin.sum_univ_three, adjustmentEnergy, factor]; ring

end

end HarmoniousTrees.CompactDense
