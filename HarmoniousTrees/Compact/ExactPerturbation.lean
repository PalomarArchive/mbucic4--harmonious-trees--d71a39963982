module

public import HarmoniousTrees.Compact.ExactReserve
public import HarmoniousTrees.Compact.CyclicFibres

@[expose] public section

/-! Stability of the statistics used by the compact exact matching argument. -/

open Finset
open scoped BigOperators symmDiff ZMod

namespace HarmoniousTrees.CompactDense

open HallPaige WeightedGreedy

noncomputable section

variable {n : ℕ} [NeZero n]

theorem abs_card_sub_le_symmDiff {α : Type*} [DecidableEq α] (s t : Finset α) :
    |(s.card : ℝ)-t.card| ≤ (s ∆ t).card := by
  have hS : ((s \ t).card : ℝ) + (s ∩ t).card = s.card := by
    exact_mod_cast card_sdiff_add_card_inter s t
  have hT : ((t \ s).card : ℝ) + (s ∩ t).card = t.card := by
    rw [inter_comm]
    exact_mod_cast card_sdiff_add_card_inter t s
  have h₁ : ((s \ t).card : ℝ) ≤ (s ∆ t).card := by
    exact_mod_cast card_le_card (symmDiff_subset_sdiff (s := s) (t := t))
  have h₂ : ((t \ s).card : ℝ) ≤ (s ∆ t).card := by
    exact_mod_cast card_le_card (symmDiff_subset_sdiff' (s := s) (t := t))
  have hn₁ : 0 ≤ ((s \ t).card : ℝ) := by positivity
  have hn₂ : 0 ≤ ((t \ s).card : ℝ) := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem pairsFor_symmDiff_le (A R : CyclicParts n) (j k : Fin 3) (a : ZMod n) :
    (pairsFor A j k a ∆ pairsFor R j k a).card ≤ (A j ∆ R j).card + (A k ∆ R k).card := by
  let changed := (univ : Finset (ZMod n)).filter (fun x => -a-x ∈ A k ∆ R k)
  have hChanged : changed.card ≤ (A k ∆ R k).card := by
    simpa [changed, sub_eq_add_neg, add_comm] using
      int_affine_preimage_card_le (show (-1 : ℤ) ≠ 0 by decide) (-a) (A k ∆ R k)
  have hSub : pairsFor A j k a ∆ pairsFor R j k a ⊆ (A j ∆ R j) ∪ changed := by
    intro x
    simp only [pairsFor, changed, mem_union, mem_filter, mem_univ, true_and, mem_symmDiff]
    tauto
  exact (card_le_card hSub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hChanged _))

theorem pairsFor_card_change (A R : CyclicParts n) (j k : Fin 3) (a : ZMod n) :
    |((pairsFor A j k a).card : ℝ)-(pairsFor R j k a).card| ≤ (A j ∆ R j).card + (A k ∆ R k).card := by
  apply (abs_card_sub_le_symmDiff _ _).trans
  exact_mod_cast pairsFor_symmDiff_le A R j k a

theorem zeroSumDegree_eq_pairsFor_card (A : CyclicParts n) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {a : ZMod n} (ha : a ∈ A i) :
    zeroSumDegree A i a = (pairsFor A j k a).card := by
  have h := sum_exact_neighbours A hij hik hjk ha (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one, ← sum_filter] at h
  exact_mod_cast h

theorem dft_indicator_change (A R : Finset (ZMod n)) (k : ZMod n) :
    ‖𝓕 (fun x => (indicator A x : ℂ)) k - 𝓕 (fun x => (indicator R x : ℂ)) k‖ ≤ (A ∆ R).card := by
  classical
  let f (x : ZMod n) := (indicator A x : ℂ)
  let g (x : ZMod n) := (indicator R x : ℂ)
  change ‖𝓕 f k - 𝓕 g k‖ ≤ _
  rw [← Pi.sub_apply, ← map_sub, ZMod.dft_apply]
  apply (norm_sum_le _ _).trans_eq
  simp only [smul_eq_mul, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul, Pi.sub_apply]
  rw [show ((A ∆ R).card : ℝ) = ∑ x : ZMod n, indicator (A ∆ R) x by
    exact (sum_indicator (A ∆ R)).symm]
  apply sum_congr rfl
  intro x _
  by_cases hA : x ∈ A <;> by_cases hR : x ∈ R <;> simp [f,g,indicator,mem_symmDiff,hA,hR]

/-- Perturbing the random parts changes all relevant degrees and Fourier coefficients
by the number of altered vertices, up to the factor accounting for the target degree. -/
theorem exact_statistics_after_change (A R : CyclicParts n) {s m : ℕ} {u v : ℝ}
    (hs : s ≤ n) (hm : m ≤ n) (hCard : ∀ i, (A i).card = s)
    (hChange : ∀ i, ((A i ∆ R i).card : ℝ) ≤ v)
    (hRawCard : ∀ i, |((R i).card : ℝ)-m| ≤ u)
    (hRawPairs : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ a : ZMod n,
      (a ≠ 0 ∨ i = 2) → |((pairsFor R j k a).card : ℝ)-targetDegree n m| ≤ u)
    (hRawFourier : ∀ i a, a ≠ 0 → ‖𝓕 (fun x => (indicator (R i) x : ℂ)) a‖ ≤ u)
    (hZeroA : (0 : ZMod n) ∉ A 0) (hZeroB : (0 : ZMod n) ∉ A 1) :
    (∀ i a, a ∈ A i → |(zeroSumDegree A i a : ℝ)-targetDegree n s| ≤ 3*u+4*v) ∧
    (∀ i a, a ≠ 0 → ‖𝓕 (fun x => (indicator (A i) x : ℂ)) a‖ ≤ u+v) := by
  have hSize : |(s : ℝ)-m| ≤ u+v := by
    rw [← hCard 0]
    calc
      _ = |((A 0).card : ℝ)-(R 0).card + ((R 0).card-m)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans
        (add_le_add ((abs_card_sub_le_symmDiff (A 0) (R 0)).trans (hChange 0)) (hRawCard 0) |>.trans_eq (add_comm _ _))
  have hExpected : |targetDegree n s-targetDegree n m| ≤ 2*(u+v) := by
    have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
    have hScale : ((s : ℝ)+m)/n ≤ 2 := by
      rw [div_le_iff₀ hn]
      have hs' : (s : ℝ) ≤ n := by exact_mod_cast hs
      have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
      linarith
    have hEq : targetDegree n s-targetDegree n m = ((s : ℝ)-m)*(((s : ℝ)+m)/n) := by
      unfold targetDegree
      ring
    have hScale0 : 0 ≤ ((s : ℝ)+m)/n := by positivity
    rw [hEq, abs_mul, abs_of_nonneg hScale0, mul_comm 2]
    exact mul_le_mul hSize hScale hScale0 (le_trans (abs_nonneg _) hSize)
  constructor
  · intro i a ha
    have hAllowed : a ≠ 0 ∨ i = 2 := by
      fin_cases i
      · exact Or.inl (fun he => hZeroA (he ▸ ha))
      · exact Or.inl (fun he => hZeroB (he ▸ ha))
      · exact Or.inr rfl
    let j := i+1
    let k := i+2
    have hij : i ≠ j := by fin_cases i <;> decide
    have hik : i ≠ k := by fin_cases i <;> decide
    have hjk : j ≠ k := by fin_cases i <;> decide
    rw [zeroSumDegree_eq_pairsFor_card A hij hik hjk ha]
    have hPerturbed := (pairsFor_card_change A R j k a).trans (add_le_add (hChange j) (hChange k))
    have hInitial := hRawPairs i j k hij hik hjk a hAllowed
    calc
      _ = |((pairsFor A j k a).card : ℝ)-(pairsFor R j k a).card +
          ((pairsFor R j k a).card-targetDegree n m) + (targetDegree n m-targetDegree n s)| := by congr 1; ring
      _ ≤ (v+v)+u+2*(u+v) := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add hPerturbed hInitial)) (by rw [abs_sub_comm]; exact hExpected))
      _ = _ := by ring
  · intro i a ha
    calc
      _ = ‖(𝓕 (fun x => (indicator (A i) x : ℂ)) a - 𝓕 (fun x => (indicator (R i) x : ℂ)) a) +
        𝓕 (fun x => (indicator (R i) x : ℂ)) a‖ := by simp
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add
        ((dft_indicator_change (A i) (R i) a).trans (hChange i)) (hRawFourier i a ha))
        |>.trans_eq (add_comm _ _)

end

end HarmoniousTrees.CompactDense
