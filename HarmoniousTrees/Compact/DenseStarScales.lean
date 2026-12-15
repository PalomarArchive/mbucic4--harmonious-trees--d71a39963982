module

public import HarmoniousTrees.Compact.DenseBranchScales

@[expose] public section

/-! The concentration and quota errors are smaller than the allowances at the dense scales. -/

open Filter
open scoped Topology

namespace HarmoniousTrees.CompactDense

noncomputable section

theorem eventually_dense_star_tail {b K D : ℝ} (hb : 0 < b) (hb' : b ≤ 1/10000)
    (hK : 1 ≤ K) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, let N : ℝ := n
      let d := N^(1/2+b)
      let t := d/(2*N*K^2)
      let E := N^(1-100*b)
      0 ≤ t ∧ t*K ≤ 1 ∧ 0 < E ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ 4*N^(1-300*b) →
        8*N*Real.exp (-(t*d)+N*(t*K)^2)+(Real.sqrt (D*s*N)+s)/E ≤ 1/8 := by
  let Q := Real.sqrt (4*D)
  let c := 1/(4*K^2)
  have hc : 0 < c := by dsimp only [c]; positivity
  filter_upwards [eventually_dense_power_gap (32*Q) (show 1-150*b < 1-100*b by linarith),
    eventually_dense_power_gap 128 (show 1-300*b < 1-100*b by linarith),
    eventually_polynomial_exp_small 1 (show 0 < 2*b by positivity) hc (show (0:ℝ) < 1/128 by norm_num),
    eventually_ge_atTop (1 : ℕ)] with n hSmall hSmaller hTail hn
  intro N d t E
  have hN₁ : 1 ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hN : 0 < N := by linarith
  have ht : 0 ≤ t := by dsimp only [t,d]; positivity
  have hK₀ : 0 < K := by linarith
  have hd : d ≤ N := by
    dsimp only [d]
    nth_rw 2 [← Real.rpow_one N]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
  have htK : t*K ≤ 1 := by
    have hEq : t*K=d/(2*N*K) := by dsimp only [t]; field_simp
    rw [hEq,div_le_one (by positivity)]
    have h := mul_le_mul_of_nonneg_left hK hN.le
    linarith
  have hE : 0 < E := Real.rpow_pos_of_pos hN _
  refine ⟨ht,htK,hE,fun s hs hS => ?_⟩
  have hExp : -(t*d)+N*(t*K)^2 = -c*N^(2*b) := by
    have hSq : d^2=N*N^(2*b) := by
      dsimp only [d]
      rw [← Real.rpow_natCast (N^(1/2+b)) (2 : ℕ),← Real.rpow_mul hN.le,
        show (1/2+b)*(↑(2:ℕ) : ℝ)=1+2*b by push_cast; ring,Real.rpow_add hN,Real.rpow_one]
    calc
      _ = -(d^2)/(4*N*K^2) := by dsimp only [t]; field_simp; ring
      _ = _ := by rw [hSq]; dsimp only [c]; field_simp <;> ring
  have hFour : 8*N*Real.exp (-(t*d)+N*(t*K)^2) ≤ 1/16 := by
    rw [hExp]
    rw [pow_one] at hTail
    have hx : N*Real.exp (-c*N^(2*b)) < 1/128 := hTail
    linarith
  have hVariance : Real.sqrt (D*s*N) ≤ Q*N^(1-150*b) := by
    have hProd : D*s*N ≤ (4*D)*(N^(1-150*b))^2 := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS hD) hN.le).trans_eq ?_
      rw [← Real.rpow_natCast (N^(1-150*b)) (2 : ℕ),← Real.rpow_mul hN.le,
        show (1-150*b)*(↑(2:ℕ) : ℝ)=(1-300*b)+1 by push_cast; ring,Real.rpow_add hN,Real.rpow_one]
      ring
    calc
      _ ≤ Real.sqrt ((4*D)*(N^(1-150*b))^2) := Real.sqrt_le_sqrt hProd
      _ = _ := by rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  have hErr : (Real.sqrt (D*s*N)+s)/E ≤ 1/16 := by
    apply (div_le_iff₀ hE).mpr
    change (32*Q)*N^(1-150*b) ≤ E at hSmall
    change 128*N^(1-300*b) ≤ E at hSmaller
    linarith
  linarith

end

end HarmoniousTrees.CompactDense
