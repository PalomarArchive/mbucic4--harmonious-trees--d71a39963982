module

public import HarmoniousTrees.Compact.DenseBranchScales
public import HarmoniousTrees.Compact.DenseHeldLeafRepair

@[expose] public section

/-! The held-leaf catalogue tolerates the forbidden set at the dense scales. -/

open Filter
open scoped Topology

namespace HarmoniousTrees.CompactDense

noncomputable section

def heldLeafSlopeLimit (n : ℕ) (b : ℝ) : ℕ := ⌈(n : ℝ)^b⌉₊

set_option maxHeartbeats 750000 in
theorem eventually_dense_held_leaf_scale {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, (n : ℝ)^(-b)/2 ≤ p → p ≤ 1/4 →
      let K := heldLeafSlopeLimit n b
      (((n : ℝ)^3*K)*(2*Real.exp (-((n : ℝ)*(p^4)^2/(16*(3+K)^2)))) ≤ 1/8) ∧
      ∀ F : ℕ, (F : ℝ) ≤ (n : ℝ)^(1-20*b) → ((F*(3+K)+2*(1+K) : ℕ) : ℝ) ≤ (n : ℝ)*p^4/2 := by
  let C : ℝ := 1/102400
  have hC : 0 < C := by norm_num [C]
  filter_upwards [eventually_polynomial_exp_small 4 (show 0 < 1-10*b by linarith) hC (show (0:ℝ) < 1/32 by norm_num),
    eventually_dense_power_gap 352 (show 1-19*b < 1-4*b by linarith),eventually_ge_atTop (1 : ℕ)] with n hTail hGap hn
  intro p hp hp' K
  let N : ℝ := n
  have hN₁ : 1 ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hN : 0 < N := by linarith
  have hPower : 1 ≤ N^b := Real.one_le_rpow hN₁ hb.le
  have hK : (K : ℝ) ≤ 2*N^b := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ N^b by positivity)
    change (K : ℝ) < N^b+1 at h
    linarith
  have hK' : 3+(K : ℝ) ≤ 5*N^b := by linarith
  have hP : N^(-4*b)/16 ≤ p^4 := by
    refine (show N^(-4*b)/16=(N^(-b)/2)^4 by
      rw [div_pow,← Real.rpow_natCast (N^(-b)) (4 : ℕ),← Real.rpow_mul hN.le,
        show -b*(↑(4:ℕ) : ℝ) = -4*b by push_cast; ring]
      ring).trans_le (pow_le_pow_left₀ (by positivity) hp 4)
  have hPow (x : ℝ) : (N^x)^2=N^(2*x) := by
    rw [← Real.rpow_natCast (N^x) (2 : ℕ),← Real.rpow_mul hN.le]
    congr 1
    push_cast
    ring
  have hExp : C*N^(1-10*b) ≤ N*(p^4)^2/(16*(3+(K : ℝ))^2) := by
    have hPSq := pow_le_pow_left₀ (show 0 ≤ N^(-4*b)/16 by positivity) hP 2
    have hKSq := pow_le_pow_left₀ (show 0 ≤ 3+(K : ℝ) by positivity) hK' 2
    rw [div_pow,hPow,show 2*(-4*b) = -8*b by ring] at hPSq
    rw [mul_pow,hPow] at hKSq
    have hEq : N^(1-10*b)*N^(2*b)=N*N^(-8*b) := by
      rw [← Real.rpow_add hN,show 1-10*b+2*b=1+(-8*b) by ring,Real.rpow_add hN,Real.rpow_one]
    apply (le_div_iff₀ (show 0 < 16*(3+(K : ℝ))^2 by positivity)).mpr
    calc
      _ ≤ C*N^(1-10*b)*(16*(5^2*N^(2*b))) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hKSq (by norm_num)) (by positivity)
      _ = (N^(1-10*b)*N^(2*b))/(16:ℝ)^2 := by dsimp only [C]; ring
      _ = N*(N^(-8*b)/(16:ℝ)^2) := by rw [hEq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPSq hN.le
  constructor
  · have hPref : N^3*(K : ℝ) ≤ 2*N^4 := by
      have hB : N^b ≤ N := by
        nth_rw 2 [← Real.rpow_one N]
        exact Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
      calc
        _ ≤ N^3*(2*N^b) := mul_le_mul_of_nonneg_left hK (by positivity)
        _ ≤ N^3*(2*N) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (by norm_num)) (by positivity)
        _ = _ := by ring
    have hExp' := Real.exp_le_exp.mpr (neg_le_neg hExp)
    calc
      _ ≤ (2*N^4)*(2*Real.exp (-(C*N^(1-10*b)))) :=
        mul_le_mul hPref (mul_le_mul_of_nonneg_left hExp' (by norm_num)) (by positivity) (by positivity)
      _ = 4*(N^4*Real.exp (-C*N^(1-10*b))) := by rw [neg_mul]; ring
      _ ≤ _ := by linarith [show N^4*Real.exp (-C*N^(1-10*b)) < 1/32 from hTail]
  · intro F hF
    have hPower' : N^b ≤ N^(1-19*b) := Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
    have hFirst : (F : ℝ)*(3+K) ≤ 5*N^(1-19*b) := by
      calc
        _ ≤ N^(1-20*b)*(5*N^b) := mul_le_mul hF hK' (by positivity) (by positivity)
        _ = _ := by rw [← mul_left_comm,← Real.rpow_add hN,show 1-20*b+b=1-19*b by ring]
    have hSecond : 2*(1+(K : ℝ)) ≤ 6*N^(1-19*b) := by linarith
    have hChance : N^(1-4*b)/32 ≤ N*p^4/2 := by
      have h := mul_le_mul_of_nonneg_left hP hN.le
      have hEq : N*N^(-4*b)=N^(1-4*b) := by
        calc
          _ = N^(1 : ℝ)*N^(-4*b) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hN]; congr 1; ring
      rw [← mul_div_assoc,hEq] at h
      linarith
    push_cast
    change 352*N^(1-19*b) ≤ N^(1-4*b) at hGap
    linarith

end

end HarmoniousTrees.CompactDense
