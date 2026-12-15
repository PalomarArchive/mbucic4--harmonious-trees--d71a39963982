module

public import HarmoniousTrees.Compact.ExactReserve
public import HarmoniousTrees.Compact.ExactScales

@[expose] public section

/-! Combine the degree adjustment, pair reserve and universal absorber. -/

open Filter Finset
open scoped BigOperators ZMod

namespace HarmoniousTrees.CompactDense

open DenseExact HallPaige WeightedGreedy

noncomputable section

/-- The deterministic end of the compact exact matching proof. The hypotheses
describe the absorber and pair reserve that have already been set aside. -/
theorem eventually_exact_from_reserve {b C : ℝ}
    (hb : 0 < b) (hbMax : b ≤ 1/10000) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n], ∀ (A Abs R : CyclicParts n) (h : ℕ),
      let B : CyclicParts n := fun i => (A i \ Abs i) \ R i
      BalancedZero A → (0 : ZMod n) ∉ A 0 → (0 : ZMod n) ∉ A 1 →
      (∀ i, Abs i ⊆ A i) → (∀ i, R i ⊆ A i \ Abs i) → (∀ i, (R i).card = h) →
      (∀ S : CyclicParts n, BalancedZero S → (∀ i, S i ⊆ R i) →
        PerfectZeroSumMatching (fun i => Abs i ∪ S i)) →
      (n : ℝ)^(1-b)/2 ≤ (B 0).card →
      (∀ i x, x ∈ B i → |(zeroSumDegree B i x : ℝ)-targetDegree n (B 0).card| ≤
        C*(n : ℝ)^(1-25*b)) →
      (∀ i a, a ≠ 0 → ‖𝓕 (fun x => (indicator (B i) x : ℂ)) a‖ ≤ C*(n : ℝ)^(1-25*b)) →
      (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ a : ZMod n,
        (a ≠ 0 ∨ i = 2) → 6*denseExactApproxCutoff n < (pairsFor R j k a).card) →
      PerfectZeroSumMatching A := by
  filter_upwards [eventually_exact_approx hb hbMax hC] with n hApprox
  intro hn A Abs R h B hA hZeroA hZeroB hAbsSub hRSub hRCard hAbsorbs hB hDegree hFourier hPairs
  have hAbsPerfect : PerfectZeroSumMatching Abs := by
    simpa using hAbsorbs (fun _ => ∅) ⟨fun _ => rfl, by simp⟩ (fun _ => empty_subset _)
  have hAbsBalanced : BalancedZero Abs := by
    obtain ⟨M, hM, rfl⟩ := exists_matching_of_perfect hAbsPerfect
    exact hM.balanced
  have hRemaining : BalancedZero (fun i => A i \ Abs i) := balanced_difference hA hAbsBalanced hAbsSub
  have hCard (i : Fin 3) : (B i).card = (B 0).card := by
    change ((A i \ Abs i) \ R i).card = ((A 0 \ Abs 0) \ R 0).card
    rw [card_sdiff_of_subset (hRSub i), card_sdiff_of_subset (hRSub 0),
      hRCard i, hRCard 0, hRemaining.1 i]
  obtain ⟨M,hM,hMSub,hMissed⟩ := hApprox B hCard hB hDegree hFourier
  apply finish_with_pair_reserve hA hAbsSub hRSub hAbsorbs hM hMSub
    (fun i => (hMissed i).le)
  intro i x hx
  have hxA : x ∈ A i := sdiff_subset (sdiff_subset hx)
  have hx0 : x ≠ 0 ∨ i = 2 := by
    fin_cases i
    · exact Or.inl (fun he => hZeroA (he ▸ hxA))
    · exact Or.inl (fun he => hZeroB (he ▸ hxA))
    · exact Or.inr rfl
  let j := i + 1
  let k := i + 2
  have hij : i ≠ j := by fin_cases i <;> decide
  have hik : i ≠ k := by fin_cases i <;> decide
  have hjk : j ≠ k := by fin_cases i <;> decide
  obtain ⟨F,hFan,hSize⟩ := fan_of_reserve_pairs R hij hik hjk x
  exact ⟨F,hFan,by rw [hSize]; exact hPairs i j k hij hik hjk x hx0⟩

end

end HarmoniousTrees.CompactDense
