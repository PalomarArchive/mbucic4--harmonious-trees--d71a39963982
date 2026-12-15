module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic

@[expose] public section

/-! Scale estimates for the weighted greedy bound of compact Lemma dense-approx. -/

open Filter
open scoped Topology

namespace HarmoniousTrees.CompactDense

noncomputable section

def denseDegreeCutoff (n : ℕ) (δ : ℝ) : ℕ := ⌈(n : ℝ)^(3*δ)⌉₊

def denseApproxCutoff (n s : ℕ) (δ : ℝ) : ℕ := ⌊(s : ℝ)*(n : ℝ)^(-δ)⌋₊

private theorem compound_power {N : ℝ} (hN : 0 ≤ N) (a : ℝ) (k : ℕ) :
    (N^a)^k = N^(a*(k : ℝ)) := by rw [Real.rpow_mul hN, Real.rpow_natCast]

private theorem approximate_normalized_bound {N S T R B δ : ℝ}
    (hN : 1 ≤ N) (hδ : 0 < δ) (hS : N^(1-6*δ)/4 ≤ S) (hT : 0 < T)
    (hCutoff : S*N^(-δ)/2 ≤ T) (hR0 : 0 ≤ R) (hR : R ≤ N^(1-50*δ))
    (hB0 : 0 ≤ B) (hB : B ≤ N^(1/2+δ)) :
    (S/T)^13*(3*B^2*R/(S^2/N)^2 + 100*R/(S^2/N)) ≤
      (2 : ℝ)^13*(768+1600)*N^(-11*δ) := by
  let D := S^2/N
  have hNpos : 0 < N := by linarith
  have hSpos : 0 < S := lt_of_lt_of_le (by positivity) hS
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hDL : 0 < N^(1-12*δ)/16 := by positivity
  have hD : N^(1-12*δ)/16 ≤ D := by
    calc
      _ = (N^(1-6*δ)/4)^2/N := by
        rw [div_pow, compound_power (by positivity) _ 2]
        rw [show (1-6*δ)*(2 : ℕ) = (1-12*δ)+1 by push_cast; ring, Real.rpow_add hNpos, Real.rpow_one]
        field_simp [hNpos.ne']; norm_num
      _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hS 2) hNpos.le
  have hBsq : B^2 ≤ N^(1+2*δ) := by
    calc
      _ ≤ (N^(1/2+δ))^2 := pow_le_pow_left₀ hB0 hB 2
      _ = _ := by rw [compound_power hNpos.le]; congr 1; push_cast; ring
  have hNumerator : 3*B^2*R ≤ 3*N^(2-48*δ) := by
    calc
      _ ≤ 3*N^(1+2*δ)*N^(1-50*δ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hBsq (by norm_num)) hR hR0 (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring
  have hDegreeTerm : 3*B^2*R/D^2 ≤ 768*N^(-24*δ) := by
    apply (div_le_iff₀ (sq_pos_of_pos hDpos)).2
    have hScale : 768*N^(-24*δ)*(N^(1-12*δ)/16)^2 = 3*N^(2-48*δ) := by
      rw [div_pow, compound_power hNpos.le (1-12*δ) 2]
      rw [show (1-12*δ)*(2 : ℕ) = 2-24*δ by push_cast; ring]
      calc
        _ = 3*(N^(-24*δ)*N^(2-24*δ)) := by ring
        _ = _ := by rw [← Real.rpow_add hNpos]; congr 2; ring
    exact (hNumerator.trans_eq hScale.symm).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hDL.le hD 2) (by positivity))
  have hCodegreeTerm : 100*R/D ≤ 1600*N^(-38*δ) := by
    apply (div_le_iff₀ hDpos).2
    have hScale : 1600*N^(-38*δ)*(N^(1-12*δ)/16) = 100*N^(1-50*δ) := by
      calc
        _ = 100*(N^(-38*δ)*N^(1-12*δ)) := by ring
        _ = _ := by rw [← Real.rpow_add hNpos]; congr 2; ring
    exact ((mul_le_mul_of_nonneg_left hR (by norm_num : 0 ≤ (100 : ℝ))).trans_eq hScale.symm).trans
      (mul_le_mul_of_nonneg_left hD (by positivity))
  have hRatio : S/T ≤ 2*N^δ := by
    apply (div_le_iff₀ hT).2
    have hCancel : 2*N^δ*(S*N^(-δ)/2) = S := by
      calc
        _ = S*(N^δ*N^(-δ)) := by ring
        _ = _ := by rw [← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero, mul_one]
    exact hCancel.symm.trans_le (mul_le_mul_of_nonneg_left hCutoff (by positivity))
  have hRpow : N^(-38*δ) ≤ N^(-24*δ) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hTotalTerms : 3*B^2*R/D^2 + 100*R/D ≤ (768+1600)*N^(-24*δ) := by
    rw [add_mul]
    exact add_le_add hDegreeTerm (hCodegreeTerm.trans (mul_le_mul_of_nonneg_left hRpow (by norm_num)))
  change (S/T)^13*(3*B^2*R/D^2 + 100*R/D) ≤ _
  calc
    _ ≤ (2*N^δ)^13*((768+1600)*N^(-24*δ)) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hRatio 13) hTotalTerms (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow, compound_power hNpos.le δ 13]
      calc
        _ = (2:ℝ)^13*(768+1600)*(N^(δ*(13 : ℕ))*N^(-24*δ)) := by ring
        _ = _ := by rw [← Real.rpow_add hNpos]; congr 2; push_cast; ring

theorem eventually_denseApprox_scales {δ : ℝ} (hδ : 0 < δ) (hδUpper : δ ≤ 1/100) :
    ∀ᶠ n : ℕ in atTop, ∀ (s r : ℕ), (n : ℝ)/(denseDegreeCutoff n δ : ℝ)^2 ≤ s →
      (r : ℝ) ≤ (n : ℝ)^(1-50*δ) →
      0 < denseApproxCutoff n s δ ∧ denseApproxCutoff n s δ ≤ s ∧
      ((s : ℝ)/(denseApproxCutoff n s δ : ℝ))^13 *
        (3*((n : ℝ)^(1/2+δ))^2*(r : ℝ)/((s : ℝ)^2/n)^2 + 100*r/((s : ℝ)^2/n)) ≤ 1/2 := by
  have hGrowExp : 0 < 1-7*δ := by linarith
  have hGrow : ∀ᶠ n : ℕ in atTop, 8 ≤ (n : ℝ)^(1-7*δ) :=
    ((tendsto_rpow_atTop hGrowExp).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 8)
  have hDecay : ∀ᶠ n : ℕ in atTop, (2 : ℝ)^13*(768+1600)*(n : ℝ)^(-11*δ) ≤ 1/2 := by
    have hLim := ((tendsto_rpow_neg_atTop (show 0 < 11*δ by positivity)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).const_mul
        ((2 : ℝ)^13*(768+1600))
    have hLim' : Tendsto (fun n : ℕ => (2 : ℝ)^13*(768+1600)*(n : ℝ)^(-11*δ)) atTop (𝓝 0) := by
      simpa only [mul_zero, neg_mul, Function.comp_def] using hLim
    exact (hLim'.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))).mono (fun _ hn => hn.le)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hGrow, hDecay] with n hn hGrow hDecay s r hSize hR
  let N : ℝ := n
  let M : ℕ := denseDegreeCutoff n δ
  let T : ℕ := denseApproxCutoff n s δ
  have hN : 1 ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hnPos : 0 < N := by linarith
  have hPower : 1 ≤ N^(3*δ) := Real.one_le_rpow hN (by positivity)
  have hMpos : 0 < (M : ℝ) := by
    have hM : N^(3*δ) ≤ (M : ℝ) := Nat.le_ceil _
    linarith
  have hM : (M : ℝ) ≤ 2*N^(3*δ) := by
    have h := Nat.ceil_lt_add_one (a := N^(3*δ)) (by positivity : 0 ≤ N^(3*δ))
    change (M : ℝ) < N^(3*δ)+1 at h
    linarith
  have hS : N^(1-6*δ)/4 ≤ (s : ℝ) := by
    calc
      _ = N/(2*N^(3*δ))^2 := by
        rw [mul_pow, compound_power hnPos.le, show (3*δ)*(2 : ℕ) = 6*δ by push_cast; ring,
          Real.rpow_sub hnPos, Real.rpow_one]
        field_simp; norm_num
      _ ≤ N/(M : ℝ)^2 := div_le_div_of_nonneg_left hnPos.le (sq_pos_of_pos hMpos)
        (pow_le_pow_left₀ hMpos.le hM 2)
      _ ≤ _ := hSize
  have hGrow' : 2 ≤ (s : ℝ)*N^(-δ) := by
    have h := mul_le_mul_of_nonneg_right hS (show 0 ≤ N^(-δ) by positivity)
    have hFactor : N^(1-6*δ)/4*N^(-δ) = N^(1-7*δ)/4 := by
      rw [div_mul_eq_mul_div, ← Real.rpow_add hnPos]
      congr 2
      ring
    rw [hFactor] at h
    linarith
  have hT : (s : ℝ)*N^(-δ)/2 ≤ (T : ℝ) := by
    have h := Nat.lt_floor_add_one ((s : ℝ)*N^(-δ))
    change (s : ℝ)*N^(-δ) < (T : ℝ)+1 at h
    linarith
  have hTpos : 0 < (T : ℝ) := by linarith
  have hTS : T ≤ s := by
    have h : N^(-δ) ≤ 1 := by
      rw [← Real.rpow_zero N]
      exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
    have hLower : (T : ℝ) ≤ (s : ℝ)*N^(-δ) := Nat.floor_le (by positivity)
    have hBound : (s : ℝ)*N^(-δ) ≤ (s : ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg s : (0 : ℝ) ≤ (s : ℝ))
    exact_mod_cast hLower.trans hBound
  refine ⟨show 0 < T from by exact_mod_cast hTpos, hTS, ?_⟩
  exact (approximate_normalized_bound hN hδ hS hTpos hT (Nat.cast_nonneg r) hR (by positivity) le_rfl).trans hDecay

end

end HarmoniousTrees.CompactDense
