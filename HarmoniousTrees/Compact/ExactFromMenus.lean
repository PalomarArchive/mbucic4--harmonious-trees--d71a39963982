module

public import HarmoniousTrees.Compact.ExactFromAbsorber
public import HarmoniousTrees.Compact.ExactReserveBudget

@[expose] public section

/-! The raw matching statistics and the signed affine catalogue imply exact matching after small changes. -/

open Finset Filter
open scoped BigOperators symmDiff ZMod

namespace HarmoniousTrees.CompactDense

open DenseExact HallPaige WeightedGreedy

noncomputable section

theorem eventually_exact_from_signed_menus {b : ℝ} (hb : 0 < b) (hbMax : b ≤ 1/10000) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n], ∀ (A Raw : CyclicParts n) (s m : ℕ),
      let B := (n : ℝ)^(1-25*b)
      BalancedZero A → (0 : ZMod n) ∉ A 0 → (0 : ZMod n) ∉ A 1 →
      (A 0).card = s → m ≤ n →
      (n : ℝ)^(1-b)/2+2*B ≤ s → (s : ℝ) ≤ 2*(n : ℝ)^(1-b) →
      (∀ i, ((Raw i ∆ A i).card : ℝ) ≤ (n : ℝ)^(1-50*b)) →
      (∀ i, |((Raw i).card : ℝ)-m| ≤ B) →
      (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ a : ZMod n,
        (a ≠ 0 ∨ i = 2) →
        |((pairsFor Raw j k a).card : ℝ)-targetDegree n m| ≤ B) →
      (∀ i a, a ≠ 0 → ‖𝓕 (fun x => (indicator (Raw i) x : ℂ)) a‖ ≤ B) →
      (n : ℝ)^(1-2*b)/8 + 3*B ≤ targetDegree n m →
      ∀ shifts : Fin 3 → Fin 3 → Finset (ZMod n),
      (∀ i j, 0 ∈ shifts i j) → (∀ i j, shifts i j ⊆ blockPartShifts n i j) →
      (∀ i j, (shifts i j).card ≤ D) →
      (∀ M : SignedMenu n, signedMenuCompatible M shifts →
        ∃ choices : Finset (ZMod n), (n : ℝ)^(1-15*b) < choices.card ∧
        ∀ z ∈ choices, ∀ i ∈ signedMenuActive M, signedMenuValue M i z ∈ (flipThird Raw) (signedMenuPart M i)) →
      PerfectZeroSumMatching A := by
  have hBig : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ)^(1-40*b) := by
    have hN := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    exact ((tendsto_rpow_atTop (by linarith : 0 < 1-40*b)).comp hN).eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_exact_from_small_absorbers hb hbMax,eventually_exact_reserve_budget hb hbMax D,
    hBig,eventually_ge_atTop (1:ℕ)] with n hFinish hBudget hBig hn
  intro inst A Raw s m B hBal hZero0 hZero1 hSize hm hSLo hSHi hClose hCard hPair hFour hD
    shifts hZeroShift hShift hShiftD hSupply
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hClose' (i : Fin 3) : ((A i ∆ Raw i).card : ℝ) ≤ B := by
    rw [symmDiff_comm]
    exact (hClose i).trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith))
  apply hFinish A Raw s m hBal hZero0 hZero1 hSize hm hSLo hSHi hClose' hCard hPair hFour hD
  intro R hR hSizeR
  have hPos : 0 < (taggedVertices R).card := by
    have hReserve : 1 ≤ denseExactReserveSize n b := by
      unfold denseExactReserveSize
      apply Nat.le_floor
      simpa only [Nat.cast_one] using hBig
    rw [card_taggedVertices,tripleSize,Fin.sum_univ_three,hSizeR,hSizeR,hSizeR]
    omega
  obtain ⟨hDigits,hLarge,hMenuBound,hCost⟩ := hBudget A Raw R hSizeR hClose
  obtain ⟨Abs,hSub,hSize,hAbsorb⟩ :=
    build_reserve_absorber A Raw R hR hPos hDigits hZero0 hZero1 shifts D _ hZeroShift hShift hShiftD
      hLarge hCost (fun M hM => by
        obtain ⟨C,hC,hUsed⟩ := hSupply M hM
        exact ⟨C,by exact_mod_cast hMenuBound.trans hC,hUsed⟩)
  refine ⟨Abs,hSub,fun i => ?_,hAbsorb⟩
  have hPart := (single_le_sum (f := fun j => (Abs j).card) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hSize
  have hPart' : ((Abs i).card : ℝ) ≤ ⌊(n : ℝ)^(1-25*b)⌋₊ := by exact_mod_cast hPart
  exact hPart'.trans (Nat.floor_le (by positivity))

end

end HarmoniousTrees.CompactDense
