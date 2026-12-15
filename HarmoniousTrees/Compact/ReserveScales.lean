module

public import HarmoniousTrees.Compact.ReserveSampling
public import HarmoniousTrees.Compact.ExactScales

@[expose] public section

/-! Asymptotic sizes in the compact appendix's reserve sampling. -/

open Finset Filter
open scoped BigOperators Topology

namespace HarmoniousTrees.CompactDense

noncomputable section

def denseExactReserveSize (n : ℕ) (b : ℝ) : ℕ := ⌊(n : ℝ)^(1-40*b)⌋₊

private theorem eventually_thinning_error :
    ∀ᶠ n : ℕ in atTop,
      (3+9*(n : ℝ))*(2*Real.exp (-(n : ℝ)^(1/5 : ℝ)/12)) < 1 := by
  have hN := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hBase := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (5 : ℝ) (1/12 : ℝ)
    (by norm_num : (0 : ℝ) < 1/12)
  have hPow : Tendsto (fun n : ℕ => (n : ℝ)^(1/5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/5)).comp hN
  have hSmall : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ)^(1/5 : ℝ))^(5 : ℝ)*Real.exp (-(1/12)*((n : ℝ)^(1/5 : ℝ))) < 1/24 :=
    (hBase.comp hPow).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/24))
  filter_upwards [hSmall, eventually_ge_atTop (1 : ℕ)] with n hSmall hn
  have hN₀ : 0 ≤ (n : ℝ) := by positivity
  have hN₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  rw [← Real.rpow_mul hN₀, show ((1/5 : ℝ)*5) = 1 by norm_num, Real.rpow_one,
    show ∀ x : ℝ, -(1/12)*x = -x/12 by intro; ring] at hSmall
  have hConst : 3+9*(n : ℝ) ≤ 12*(n : ℝ) := by linarith
  calc
    _ ≤ (12*(n : ℝ))*(2*Real.exp (-(n : ℝ)^(1/5 : ℝ)/12)) :=
      mul_le_mul_of_nonneg_right hConst (by positivity)
    _ = 24*((n : ℝ)*Real.exp (-(n : ℝ)^(1/5 : ℝ)/12)) := by ring
    _ < _ := by linarith

set_option maxHeartbeats 950000 in
theorem eventually_has_pair_reserve {b : ℝ} (hb : 0 < b) (hbMax : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n], ∀ (A : CyclicParts n) (s : ℕ),
      (∀ i, (A i).card = s) →
      (n : ℝ)^(1-b)/2 ≤ s → (s : ℝ) ≤ 2*(n : ℝ)^(1-b) →
      (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ a : ZMod n,
        (a ≠ 0 ∨ i = 2) → (n : ℝ)^(1-2*b)/8 ≤ (pairsFor A j k a).card) →
      ∃ R : CyclicParts n, (∀ i, R i ⊆ A i) ∧ (∀ i, (R i).card = denseExactReserveSize n b) ∧
        ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ a : ZMod n,
          (a ≠ 0 ∨ i = 2) → 6*denseExactApproxCutoff n < (pairsFor R j k a).card := by
  have hN := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hCut : ∀ᶠ n : ℕ in atTop, 2 ≤ (n : ℝ)^(1-40*b) :=
    ((tendsto_rpow_atTop (by linarith : 0 < 1-40*b)).comp hN).eventually (eventually_ge_atTop 2)
  have hGrow : ∀ᶠ n : ℕ in atTop, 16 ≤ (n : ℝ)^(39*b) :=
    ((tendsto_rpow_atTop (by positivity : 0 < 39*b)).comp hN).eventually (eventually_ge_atTop 16)
  have hGap : ∀ᶠ n : ℕ in atTop, 1536 ≤ (n : ℝ)^(1/100-80*b) :=
    ((tendsto_rpow_atTop (by linarith : 0 < 1/100-80*b)).comp hN).eventually (eventually_ge_atTop 1536)
  filter_upwards [hCut,hGrow,hGap,eventually_thinning_error,eventually_ge_atTop (1 : ℕ)]
    with n hCut hGrow hGap hError hn
  intro inst A s hs hLower hUpper hPairs
  let N : ℝ := n
  let S : ℝ := s
  let h := denseExactReserveSize n b
  let d := N^(3/5 : ℝ)
  let t := d/(6*N)
  let q := ((h : ℝ)+d)/S
  have hN₁ : 1 ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hN₀ : 0 < N := by linarith
  have hS₀ : 0 < S := (by positivity : 0 < N^(1-b)/2).trans_le hLower
  have hHLower : N^(1-40*b)/2 ≤ (h : ℝ) := by
    have hFloor := Nat.lt_floor_add_one (N^(1-40*b))
    change N^(1-40*b) < (h : ℝ)+1 at hFloor
    linarith
  have hHUpper : (h : ℝ) ≤ N^(1-40*b) := Nat.floor_le (by positivity)
  have hDUpper : d ≤ N^(1-40*b) := Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
  have hDLinear : d ≤ N := by
    simpa only [d,Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num : (3/5 : ℝ) ≤ 1)
  have ht : 0 ≤ t := by dsimp only [t,d]; positivity
  have ht' : t ≤ 1 := by
    apply (div_le_one (show 0 < 6*N by positivity)).mpr
    linarith
  have hq : 0 ≤ q := by dsimp only [q,d]; positivity
  have hQUpper : q ≤ 4*N^(-(39*b)) := by
    apply (div_le_iff₀ hS₀).mpr
    have hEq : (4*N^(-(39*b)))*(N^(1-b)/2) = 2*N^(1-40*b) := by
      calc
        _ = 2*(N^(-(39*b))*N^(1-b)) := by ring
        _ = _ := by rw [← Real.rpow_add hN₀]; congr 2; ring
    have hBound := mul_le_mul_of_nonneg_left hLower (show 0 ≤ 4*N^(-(39*b)) by positivity)
    rw [hEq] at hBound
    linarith
  have hq' : q ≤ 1/4 := by
    apply hQUpper.trans
    rw [Real.rpow_neg hN₀.le, ← div_eq_mul_inv]
    apply (div_le_iff₀ (show 0 < N^(39*b) by positivity)).mpr
    linarith
  have hQLower : N^(-(39*b))/4 ≤ q := by
    apply (le_div_iff₀ hS₀).mpr
    have hEq : (N^(-(39*b))/4)*(2*N^(1-b)) = N^(1-40*b)/2 := by
      calc
        _ = (N^(-(39*b))*N^(1-b))/2 := by ring
        _ = _ := by rw [← Real.rpow_add hN₀]; congr 2; ring
    have hBound := mul_le_mul_of_nonneg_left hUpper (show 0 ≤ N^(-(39*b))/4 by positivity)
    rw [hEq] at hBound
    linarith [show 0 ≤ d by positivity]
  have hFail : (3+9*N)*(2*Real.exp (-(t*d)+3*N*t^2)) < 1 := by
    have hPower : d^2 = N^(6/5 : ℝ) := by
      change (N^(3/5 : ℝ))^2 = _
      rw [← Real.rpow_natCast (N^(3/5 : ℝ)) (2:ℕ), ← Real.rpow_mul hN₀.le]; norm_num
    have hExp : -(t*d)+3*N*t^2 = -N^(1/5 : ℝ)/12 := by
      calc
        _ = -(d^2)/(12*N) := by dsimp only [t]; field_simp; ring
        _ = _ := by
          rw [hPower, show (6/5 : ℝ) = 1/5+1 by norm_num, Real.rpow_add hN₀, Real.rpow_one]
          field_simp
    rwa [hExp]
  have hMean : S*q = (h : ℝ)+d := by
    dsimp only [q]
    field_simp
  obtain ⟨R,hR,hCards,hCount⟩ := exists_equal_reserve A hs hq hq' ht ht'
    hMean.symm.le (show S*q+d ≤ (h : ℝ)+2*d by rw [hMean]; linarith) hFail
  refine ⟨R,hR,hCards,fun i j k hij hik hjk a hAllowed => ?_⟩
  have hDensity := hPairs i j k hij hik hjk a hAllowed
  have hNonneg : 0 ≤ N^(-(39*b))/4 := by positivity
  have hPairDensity :
      N^(1-80*b)/128 ≤ ((pairsFor A j k a).card : ℝ)*q^2 := by
    calc
      _ = (N^(1-2*b)/8)*(N^(-(39*b))/4)^2 := by
        symm
        rw [div_pow, ← Real.rpow_natCast (N^(-(39*b))) (2:ℕ), ← Real.rpow_mul hN₀.le]
        calc
          _ = (N^(1-2*b)*N^(-(39*b)*(2 : ℕ)))/128 := by ring
          _ = _ := by rw [← Real.rpow_add hN₀]; congr 2; push_cast; ring
      _ ≤ _ := mul_le_mul hDensity (pow_le_pow_left₀ hNonneg hQLower 2) (by positivity) (by positivity)
  have hPairLarge : 12*N^(99/100 : ℝ) ≤ N^(1-80*b)/128 := by
    have hh := mul_le_mul_of_nonneg_left hGap (show 0 ≤ N^(99/100 : ℝ) by positivity)
    change N^(99/100 : ℝ)*1536 ≤ N^(99/100 : ℝ)*N^(1/100-80*b) at hh
    rw [← Real.rpow_add hN₀, show (99/100 : ℝ)+(1/100-80*b)=1-80*b by ring] at hh
    linarith
  have hCutUpper : (denseExactApproxCutoff n : ℝ) ≤ N^(99/100 : ℝ) := Nat.floor_le (by positivity)
  have hSmallD : d ≤ N^(99/100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num)
  have hPos : 0 < N^(99/100 : ℝ) := by positivity
  have hFinal := hCount j k hjk a
  exact_mod_cast (show 6*(denseExactApproxCutoff n : ℝ) < ((pairsFor R j k a).card : ℝ) by
    linarith [hPairLarge.trans hPairDensity])

end

end HarmoniousTrees.CompactDense
