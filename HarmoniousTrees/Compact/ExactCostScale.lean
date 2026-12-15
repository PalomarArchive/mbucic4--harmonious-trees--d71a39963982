module

public import HarmoniousTrees.Compact.ExactAbsorberAssembly
public import HarmoniousTrees.Compact.MenuScales

@[expose] public section

/-! The library and all its fresh vertices fit inside the asymptotic reserve budget. -/

open Finset Filter
open scoped BigOperators Topology

namespace HarmoniousTrees.CompactDense

open DenseExact HallPaige

noncomputable section

variable {n : ℕ} [NeZero n]

theorem reserve_library_cost_polynomial {R : Triple (ZMod n)} (L : ReserveRelationLibrary R)
    (digits q : ℕ) (hq : 1 ≤ q) (hDigit : digits ≤ q) (hDepth : L.d ≤ q) :
    reserveLibraryCost L digits ≤ 10^12*(taggedVertices R).card*q^7 := by
  let r := (taggedVertices R).card
  let J := 2^L.d*(2+digits+L.d*(2+digits))
  let N := 2*(digits+3)
  let F := 16*((2+digits)*(1+2*L.d))
  have hN : N ≤ 8*q := by dsimp only [N]; omega
  have hD : 2+digits ≤ 3*q := by omega
  have hDF : 1+2*L.d ≤ 3*q := by omega
  have hF : F ≤ 144*q^2 := by
    calc
      _ ≤ 16*((3*q)*(3*q)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hD hDF)
      _ = _ := by ring
  have hPow : 2^L.d ≤ 2*r := by
    simpa only [ReserveMarking.card_cube] using L.bounded_size
  have hJ : J ≤ 12*r*q^2 := by
    calc
      _ = 2^L.d*((2+digits)*(1+L.d)) := by unfold J; ring
      _ ≤ (2*r)*((3*q)*(2*q)) := Nat.mul_le_mul hPow (Nat.mul_le_mul hD (by omega))
      _ = _ := by ring
  have hK : reserveBlockSizeBound digits ≤ 67*q := by unfold reserveBlockSizeBound; omega
  let O := (L.occurrences digits).card
  let T := (L.tokens digits).card
  let A := (L.allBlocks digits).card
  have hT : T ≤ 192*r*q^2 := calc
    _ ≤ 16*J := L.tokens_card_le digits
    _ ≤ 16*(12*r*q^2) := Nat.mul_le_mul_left _ hJ
    _ = _ := by ring
  have hO : O ≤ 1536*r*q^3 := calc
    _ ≤ N*(16*J) := L.occurrences_card_le digits
    _ ≤ (8*q)*(16*(12*r*q^2)) := Nat.mul_le_mul hN (Nat.mul_le_mul_left _ hJ)
    _ = _ := by ring
  have h2to6 : r*q^2 ≤ r*q^6 := Nat.mul_le_mul_left _ (pow_le_pow_right₀ hq (by decide))
  have h3to7 : r*q^3 ≤ r*q^7 := Nat.mul_le_mul_left _ (pow_le_pow_right₀ hq (by decide))
  have hA : A ≤ 1770000*r*q^6 := calc
    _ ≤ T+O*(N*F) := L.allBlocks_card_le digits
    _ ≤ 192*(r*q^2)+(1536*r*q^3)*((8*q)*(144*q^2)) := by
      rw [← mul_assoc (192 : ℕ) r]
      exact Nat.add_le_add hT (Nat.mul_le_mul hO (Nat.mul_le_mul hN hF))
    _ ≤ 192*(r*q^6)+(1536*r*q^3)*((8*q)*(144*q^2)) := Nat.add_le_add_right (Nat.mul_le_mul_left 192 h2to6) _
    _ = (192+1536*8*144)*(r*q^6) := by ring
    _ ≤ _ := by rw [mul_assoc (1770000 : ℕ) r]; exact Nat.mul_le_mul_right _ (by decide)
  unfold reserveLibraryCost
  rw [card_product,card_univ,Fintype.card_bool]
  change 8*(O*2)+A*(6*reserveBlockSizeBound digits) ≤ _
  calc
    _ ≤ 8*((1536*r*q^3)*2)+(1770000*r*q^6)*(6*(67*q)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hO))
        (Nat.mul_le_mul hA (Nat.mul_le_mul_left _ hK))
    _ = 24576*(r*q^3)+(1770000*r*q^6)*(6*(67*q)) := by ring
    _ ≤ 24576*(r*q^7)+(1770000*r*q^6)*(6*(67*q)) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ h3to7) _
    _ = (24576+1770000*6*67)*(r*q^7) := by ring
    _ ≤ _ := by rw [mul_assoc (10^12 : ℕ) r]; exact Nat.mul_le_mul_right _ (by decide)

theorem eventually_binary_capacity {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, 6*n < 2^⌈(n : ℝ)^a⌉₊ := by
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_polynomial_exp_small 1 ha hLog (show (0 : ℝ) < 1/6 by norm_num)] with n hTail
  rw [pow_one,show -Real.log 2*(n : ℝ)^a = -(Real.log 2*(n : ℝ)^a) by ring,
    Real.exp_neg] at hTail
  have hBound : 6*(n : ℝ) < Real.exp (Real.log 2*(n : ℝ)^a) := by
    have h := (mul_inv_lt_iff₀ (Real.exp_pos _)).mp hTail
    linarith
  have hRound : (n : ℝ)^a ≤ (⌈(n : ℝ)^a⌉₊ : ℝ) := Nat.le_ceil _
  have hExpo := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hRound hLog.le)
  have hCast : Real.exp (Real.log 2*(⌈(n : ℝ)^a⌉₊ : ℝ)) = (2 : ℝ)^⌈(n : ℝ)^a⌉₊ := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hCast] at hExpo
  exact_mod_cast hBound.trans_le hExpo

end

end HarmoniousTrees.CompactDense
