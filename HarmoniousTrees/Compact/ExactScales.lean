module

public import HarmoniousTrees.Compact.ExactApproximate
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! The literal `n^0.99` greedy cutoff in the compact appendix. -/

open Filter Finset
open scoped Topology BigOperators ZMod

namespace HarmoniousTrees.CompactDense

open HallPaige WeightedGreedy

noncomputable section

def denseExactApproxCutoff (n : ℕ) : ℕ := ⌊(n : ℝ)^(99/100 : ℝ)⌋₊

private theorem eventually_decay_le (C : ℝ) {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, C*N^(-p) ≤ ε := by
  have h : Tendsto (fun N : ℝ => C*N^(-p)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hp).const_mul C
  exact (h.eventually (gt_mem_nhds hε)).mono (fun _ hN => hN.le)

private theorem scaled_square {N : ℝ} (hN : 0 ≤ N) (a k : ℝ) :
    (k*N^a)^2 = k^2*N^(2*a) := by
  rw [mul_pow, ← Real.rpow_natCast (N^a) (2 : ℕ), ← Real.rpow_mul hN]
  congr 2
  push_cast
  ring

set_option maxHeartbeats 1100000 in
theorem eventually_exact_approx_scales {b C : ℝ} (hb : 0 < b) (hbMax : b ≤ 1/10000) (hC : 0 ≤ C) :
    ∃ rounds : ℕ, ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, (n : ℝ)^(1-b)/2 ≤ s → s ≤ n →
      let B := C*(n : ℝ)^(1-25*b)
      let d := targetDegree n s
      let cut := denseExactApproxCutoff n
      0 < cut ∧ cut ≤ s ∧ B ≤ d ∧ (11 : ℝ)^rounds*B/d ≤ 1/2 ∧
      (9*(B/d)^2)^rounds*(3*(s : ℝ)*B^2) ≤ 1 ∧
      ((s : ℝ)/(cut : ℝ))^13*(1/((s : ℝ)*d^2)+200/d) ≤ 1/2 := by
  obtain ⟨rounds, hRounds⟩ := exists_nat_gt (3/(46*b))
  have hpEnergy : 0 < 46*b*(rounds : ℝ)-3 := by
    have h := (div_lt_iff₀ (by positivity : 0 < 46*b)).1 hRounds
    linarith
  have hGap : 0 < 1/100-b := by linarith
  have hN := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hGapPow : ∀ᶠ n : ℕ in atTop, 2 ≤ (n : ℝ)^(1/100-b) :=
    ((tendsto_rpow_atTop hGap).comp hN).eventually (eventually_ge_atTop 2)
  have hCutPow : ∀ᶠ n : ℕ in atTop, 4 ≤ (n : ℝ)^(99/100 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : 0 < (99/100 : ℝ))).comp hN).eventually (eventually_ge_atTop 4)
  refine ⟨rounds, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hGapPow, hCutPow,
      hN.eventually (eventually_decay_le ((11 : ℝ)^rounds*(4*C)) (show 0 < 23*b by positivity) (by norm_num : (0 : ℝ) < 1/2)),
      hN.eventually (eventually_decay_le ((144*C^2)^rounds*(3*C^2)) hpEnergy (by norm_num : (0 : ℝ) < 1)),
      hN.eventually (eventually_decay_le ((2 : ℝ)^13*804) (by norm_num : 0 < (86/100 : ℝ)) (by norm_num : (0 : ℝ) < 1/2))]
    with n hn hGapLarge hCutLarge hDecaySmall hDecayEnergy hDecayGreedy s hs hSN
  let N : ℝ := n
  let S : ℝ := s
  let B := C*N^(1-25*b)
  let d := targetDegree n s
  let T := denseExactApproxCutoff n
  have hnOne : 1 ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hnPos : 0 < N := by linarith
  have hSpos : 0 < S := lt_of_lt_of_le (by positivity) hs
  have hDpos : 0 < d := by dsimp only [d,targetDegree]; positivity
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hD : N^(1-2*b)/4 ≤ d := by
    calc
      _ = (N^(1-b)/2)^2/N := by
        rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hnPos.le]
        rw [show (1-b)*(2 : ℕ) = (1-2*b)+1 by push_cast; ring, Real.rpow_add hnPos, Real.rpow_one]
        field_simp; norm_num
      _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs 2) hnPos.le
  have hCutLow : N^(99/100 : ℝ)/2 ≤ (T : ℝ) := by
    have h := Nat.lt_floor_add_one (N^(99/100 : ℝ))
    change N^(99/100 : ℝ) < (T : ℝ)+1 at h
    linarith
  have hTpos : 0 < (T : ℝ) := by linarith
  have hTle : T ≤ s := by
    have hPow : N^(99/100 : ℝ) ≤ N^(1-b)/2 := by
      have hh := mul_le_mul_of_nonneg_left hGapLarge (show 0 ≤ N^(99/100 : ℝ) by positivity)
      change N^(99/100 : ℝ)*2 ≤ N^(99/100 : ℝ)*N^(1/100-b) at hh
      rw [← Real.rpow_add hnPos, show (99/100 : ℝ)+(1/100-b) = 1-b by ring] at hh
      linarith
    have h := (Nat.floor_le (show 0 ≤ N^(99/100 : ℝ) by positivity)).trans (hPow.trans hs)
    exact_mod_cast h
  have hdLarge : N^(99/100 : ℝ)/4 ≤ d := by
    have h := Real.rpow_le_rpow_of_exponent_le hnOne (show (99/100 : ℝ) ≤ 1-2*b by linarith)
    exact (div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 4)).trans hD
  have hdOne : 1 ≤ d := by linarith
  have hRatio : B/d ≤ 4*C*N^(-23*b) := by
    apply (div_le_iff₀ hDpos).2
    have hEq : (4*C*N^(-23*b))*(N^(1-2*b)/4) = B := by
      calc
        _ = C*(N^(-23*b)*N^(1-2*b)) := by ring
        _ = _ := by rw [← Real.rpow_add hnPos]; congr 2; ring
    exact hEq.symm.trans_le (mul_le_mul_of_nonneg_left hD (by positivity))
  have hSmall : (11 : ℝ)^rounds*B/d ≤ 1/2 := by
    rw [mul_div_assoc]
    have hh := mul_le_mul_of_nonneg_left hRatio (show 0 ≤ (11 : ℝ)^rounds by positivity)
    have hRhs : (11 : ℝ)^rounds * (4*C*N^(-23*b)) =
        (11 : ℝ)^rounds * (4*C) * N^(-(23*b)) := by
      rw [← mul_assoc, neg_mul]
    exact (hh.trans_eq hRhs).trans hDecaySmall
  have hBd : B ≤ d := (div_le_one hDpos).1 <| by
    have hPow : 1 ≤ (11 : ℝ)^rounds := one_le_pow₀ (by norm_num)
    have hh := mul_le_mul_of_nonneg_right hPow (div_nonneg hB0 hDpos.le)
    rw [one_mul, ← mul_div_assoc] at hh
    linarith
  have hContract : (9*(B/d)^2)^rounds ≤ (144*C^2)^rounds*N^(-46*b*(rounds : ℝ)) := by
    have hh := pow_le_pow_left₀ (show 0 ≤ 9*(B/d)^2 by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRatio 2) (show (0 : ℝ) ≤ 9 by norm_num)) rounds
    refine hh.trans_eq ?_
    have hPow : (N^(2*(-23*b)))^rounds = N^(-46*b*(rounds : ℝ)) := by
      rw [← Real.rpow_natCast (N^(2*(-23*b))) rounds, ← Real.rpow_mul hnPos.le]
      congr 1
      ring
    rw [scaled_square hnPos.le, ← mul_assoc, mul_pow, hPow]
    have hFactor : 9*(4*C)^2 = 144*C^2 := by ring
    rw [hFactor]
  have hBUpper : B ≤ C*N := by
    simpa only [B, Real.rpow_one] using
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hnOne (by linarith : 1-25*b ≤ 1)) hC
  have hEnergyBound : (9*(B/d)^2)^rounds*(3*S*B^2) ≤ 1 := by
    have hInit : 3*S*B^2 ≤ 3*N*(C*N)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by dsimp only [S,N]; exact_mod_cast hSN) (by norm_num))
        (pow_le_pow_left₀ hB0 hBUpper 2) (sq_nonneg _) (by positivity)
    calc
      _ ≤ ((144*C^2)^rounds*N^(-46*b*(rounds : ℝ)))*(3*N*(C*N)^2) :=
        mul_le_mul hContract hInit (by positivity) (by positivity)
      _ = (144*C^2)^rounds*(3*C^2)*(N^(-46*b*(rounds : ℝ))*N^(3:ℝ)) := by
        rw [show (3*N*(C*N)^2) = (3*C^2)*N^(3 : ℕ) by ring,
          ← Real.rpow_natCast N (3 : ℕ)]
        norm_num <;> ring
      _ = (144*C^2)^rounds*(3*C^2)*N^(-(46*b*(rounds : ℝ)-3)) := by
        rw [← Real.rpow_add hnPos]
        congr 2
        ring
      _ ≤ _ := hDecayEnergy
  have hGranularity : S/(T : ℝ) ≤ 2*N^(1/100 : ℝ) := by
    apply (div_le_iff₀ hTpos).2
    have h0 : S ≤ N := by dsimp only [S,N]; exact_mod_cast hSN
    have hFactor : 2*N^(1/100 : ℝ)*(N^(99/100 : ℝ)/2) = N := by
      calc
        _ = N^(1/100 : ℝ)*N^(99/100 : ℝ) := by ring
        _ = _ := by rw [← Real.rpow_add hnPos, show ((1/100 : ℝ)+(99/100 : ℝ)) = 1 by norm_num, Real.rpow_one]
    exact (h0.trans_eq hFactor.symm).trans (mul_le_mul_of_nonneg_left hCutLow (by positivity))
  have hSOne : 1 ≤ S := by
    have ht : 1 ≤ T := by exact_mod_cast hTpos
    dsimp only [S]
    exact_mod_cast ht.trans hTle
  have hSmallTerms : 1/(S*d^2)+200/d ≤ 804*N^(-(99/100 : ℝ)) := by
    have hh : d ≤ S*d^2 := by
      calc
        d ≤ d*d := by nth_rw 1 [← one_mul d]; exact mul_le_mul_of_nonneg_right hdOne hDpos.le
        _ ≤ S*d^2 := by rw [← pow_two]; nth_rw 1 [← one_mul (d^2)]; exact mul_le_mul_of_nonneg_right hSOne (sq_nonneg _)
    calc
      _ ≤ 1/d+200/d := add_le_add
        (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hDpos hh) le_rfl
      _ = 201/d := by ring
      _ ≤ 201/(N^(99/100 : ℝ)/4) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hdLarge
      _ = 804/N^(99/100 : ℝ) := by ring
      _ = 804*N^(-(99/100 : ℝ)) := by rw [Real.rpow_neg hnPos.le, div_eq_mul_inv]
  have hEnd : (S/(T : ℝ))^13*(1/(S*d^2)+200/d) ≤ 1/2 := by
    calc
      _ ≤ (2*N^(1/100 : ℝ))^13*(804*N^(-(99/100 : ℝ))) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hGranularity 13) hSmallTerms (by positivity) (by positivity)
      _ = (2 : ℝ)^13*804*(N^(13/100 : ℝ)*N^(-(99/100 : ℝ))) := by
        have hPow : (N^(1/100 : ℝ))^13 = N^(13/100 : ℝ) := by
          rw [← Real.rpow_natCast (N^(1/100 : ℝ)) (13 : ℕ), ← Real.rpow_mul hnPos.le]
          norm_num
        rw [mul_pow, hPow]
        ring
      _ = (2 : ℝ)^13*804*N^(-(86/100 : ℝ)) := by
        rw [← Real.rpow_add hnPos]
        norm_num
      _ ≤ _ := hDecayGreedy
  exact ⟨show 0 < T from by exact_mod_cast hTpos, hTle, hBd, hSmall, hEnergyBound, hEnd⟩

/-- Matching after arbitrary changes, given the appendix's two deterministic
degree and Fourier bounds on the changed instance. -/
theorem eventually_exact_approx {b C : ℝ} (hb : 0 < b) (hbMax : b ≤ 1/10000) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n], ∀ (A : CyclicParts n) {s : ℕ},
      (∀ i, (A i).card = s) → (n : ℝ)^(1-b)/2 ≤ s →
      (∀ i x, x ∈ A i → |(zeroSumDegree A i x : ℝ)-targetDegree n s| ≤ C*(n : ℝ)^(1-25*b)) →
      (∀ i a, a ≠ 0 → ‖𝓕 (fun x => (indicator (A i) x : ℂ)) a‖ ≤ C*(n : ℝ)^(1-25*b)) →
      ∃ M : Finset (CyclicEdge n), Matching M ∧ (∀ i, covered M i ⊆ A i) ∧
        ∀ i, (A i \ covered M i).card = denseExactApproxCutoff n := by
  obtain ⟨rounds,hScale⟩ := eventually_exact_approx_scales hb hbMax hC
  filter_upwards [hScale] with n hScale
  intro hn A s hCard hs hDeg hFour
  have hSN : s ≤ n := by
    have h := card_le_card (subset_univ (A 0))
    rw [hCard, card_univ, ZMod.card] at h
    exact h
  obtain ⟨hCut,hCS,hBd,hSmall,hEnergy,hCutoff⟩ := hScale s hs hSN
  exact adjusted_near_perfect_matching A hCut hCS hCard (by positivity) hBd hDeg hFour rounds hSmall hEnergy hCutoff

end

end HarmoniousTrees.CompactDense
