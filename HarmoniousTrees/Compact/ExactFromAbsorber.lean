module

public import HarmoniousTrees.Compact.ExactFinish
public import HarmoniousTrees.Compact.ExactPerturbation
public import HarmoniousTrees.Compact.ReserveScales

@[expose] public section

/-! Reduce the exact matching problem to a small absorber and the raw random statistics. -/

open Finset Filter
open scoped BigOperators symmDiff ZMod

namespace HarmoniousTrees.CompactDense

open DenseExact HallPaige WeightedGreedy

noncomputable section

theorem eventually_exact_from_small_absorbers {b : ℝ} (hb : 0 < b) (hbMax : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n], ∀ (A Raw : CyclicParts n) (s m : ℕ),
      let B := (n : ℝ)^(1-25*b)
      BalancedZero A → (0 : ZMod n) ∉ A 0 → (0 : ZMod n) ∉ A 1 →
      (A 0).card = s → m ≤ n →
      (n : ℝ)^(1-b)/2+2*B ≤ s → (s : ℝ) ≤ 2*(n : ℝ)^(1-b) →
      (∀ i, ((A i ∆ Raw i).card : ℝ) ≤ B) →
      (∀ i, |((Raw i).card : ℝ)-m| ≤ B) →
      (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ a : ZMod n,
        (a ≠ 0 ∨ i = 2) →
        |((pairsFor Raw j k a).card : ℝ)-targetDegree n m| ≤ B) →
      (∀ i a, a ≠ 0 → ‖𝓕 (fun x => (indicator (Raw i) x : ℂ)) a‖ ≤ B) →
      (n : ℝ)^(1-2*b)/8 + 3*B ≤ targetDegree n m →
      (∀ R : CyclicParts n, (∀ i, R i ⊆ A i) →
        (∀ i, (R i).card = denseExactReserveSize n b) →
        ∃ Abs : CyclicParts n, (∀ i, Abs i ⊆ A i \ R i) ∧ (∀ i, ((Abs i).card : ℝ) ≤ B) ∧
          ∀ S : CyclicParts n, BalancedZero S → (∀ i, S i ⊆ R i) →
            PerfectZeroSumMatching (fun i => Abs i ∪ S i)) →
      PerfectZeroSumMatching A := by
  filter_upwards [eventually_exact_from_reserve hb hbMax (show (0 : ℝ) ≤ 15 by norm_num),
    eventually_has_pair_reserve hb hbMax, eventually_ge_atTop (1 : ℕ)] with n hFinish hRes hn
  intro inst A Raw s m B hBal hZero₁ hZero₂ hSize hm hSLo hSHi hClose hRawCard hRawPairs hRawFour hD hBuild
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hCards (i : Fin 3) : (A i).card = s := (hBal.1 i).trans hSize
  have hPairs (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a : ZMod n)
      (ha : a ≠ 0 ∨ i = 2) : (n : ℝ)^(1-2*b)/8 ≤ (pairsFor A j k a).card := by
    have hh := (abs_le.mp (pairsFor_card_change A Raw j k a)).1
    have hl := (abs_le.mp (hRawPairs i j k hij hik hjk a ha)).1
    linarith [hClose j,hClose k]
  have hSLo' : (n : ℝ)^(1-b)/2 ≤ s := by linarith
  obtain ⟨R,hRSub,hRCard,hFans⟩ := hRes A s hCards hSLo' hSHi hPairs
  obtain ⟨Abs,hAbsSub,hAbsCard,hAbsorbs⟩ := hBuild R hRSub hRCard
  have hAbsSub' (i : Fin 3) : Abs i ⊆ A i := (hAbsSub i).trans sdiff_subset
  have hRSub' (i : Fin 3) : R i ⊆ A i \ Abs i := by
    intro x hx
    exact mem_sdiff.mpr ⟨hRSub i hx,fun hAbs => (mem_sdiff.mp (hAbsSub i hAbs)).2 hx⟩
  have hThin (i : Fin 3) : ((R i).card : ℝ) ≤ B := by
    rw [hRCard i,denseExactReserveSize]
    have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith))
  let Remain : CyclicParts n := fun i => (A i \ Abs i) \ R i
  have hRemainCards (i : Fin 3) : (Remain i).card = (Remain 0).card := by
    have hAbsPerfect : PerfectZeroSumMatching Abs := by
      simpa using hAbsorbs (fun _ => ∅) ⟨fun _ => rfl,by simp⟩ (fun _ => empty_subset _)
    have hEqCard (i : Fin 3) : (Abs i).card = (Abs 0).card := by
      obtain ⟨M,hM,rfl⟩ := exists_matching_of_perfect hAbsPerfect
      exact hM.balanced.1 i
    change ((A i \ Abs i) \ R i).card = ((A 0 \ Abs 0) \ R 0).card
    rw [card_sdiff_of_subset (hRSub' i), card_sdiff_of_subset (hRSub' 0),
      card_sdiff_of_subset (hAbsSub' i), card_sdiff_of_subset (hAbsSub' 0),
      hCards i, hCards 0, hEqCard i, hRCard i, hRCard 0]
  have hDeleted (i : Fin 3) : ((Remain i ∆ A i).card : ℝ) ≤ 2*B := by
    have hSub : Remain i ∆ A i ⊆ Abs i ∪ R i := by
      intro x hx
      rcases mem_symmDiff.mp hx with ⟨hRemain,hNoA⟩ | ⟨hA,hNoRemain⟩
      · exact (hNoA (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hRemain).1).1).elim
      · by_cases hAbs : x ∈ Abs i
        · exact mem_union_left _ hAbs
        · by_cases hR : x ∈ R i
          · exact mem_union_right _ hR
          · exact (hNoRemain (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hA,hAbs⟩,hR⟩)).elim
    have hBound : ((Remain i ∆ A i).card : ℝ) ≤ (Abs i).card+(R i).card := by
      exact_mod_cast (card_le_card hSub).trans (card_union_le _ _)
    linarith [hAbsCard i,hThin i]
  have hRemainSize : (n : ℝ)^(1-b)/2 ≤ (Remain 0).card := by
    have hLoss := (abs_le.mp ((abs_card_sub_le_symmDiff (Remain 0) (A 0)).trans (hDeleted 0))).1
    rw [hSize] at hLoss
    linarith
  have hRemainClose (i : Fin 3) : ((Remain i ∆ Raw i).card : ℝ) ≤ 3*B := by
    have hh : ((Remain i ∆ Raw i).card : ℝ) ≤ (Remain i ∆ A i).card+(A i ∆ Raw i).card := by
      exact_mod_cast (card_le_card (symmDiff_triangle (Remain i) (A i) (Raw i))).trans (card_union_le _ _)
    linarith [hDeleted i,hClose i]
  have hN : (Remain 0).card ≤ n := by simpa only [card_univ,ZMod.card] using card_le_card (subset_univ (Remain 0))
  have hNoZero (i : Fin 3) (hi : 0 ∉ A i) : 0 ∉ Remain i := fun h => hi (sdiff_subset (sdiff_subset h))
  obtain ⟨hDeg,hFour⟩ := exact_statistics_after_change Remain Raw hN hm hRemainCards hRemainClose
    hRawCard hRawPairs hRawFour (hNoZero 0 hZero₁) (hNoZero 1 hZero₂)
  apply hFinish A Abs R (denseExactReserveSize n b) hBal hZero₁ hZero₂ hAbsSub' hRSub' hRCard hAbsorbs
    hRemainSize _ _ hFans
  · intro i x hx
    exact (hDeg i x hx).trans (by change 3*B+4*(3*B) ≤ 15*B; linarith)
  · intro i a ha
    exact (hFour i a ha).trans (by change B+3*B ≤ 15*B; linarith)

end

end HarmoniousTrees.CompactDense
