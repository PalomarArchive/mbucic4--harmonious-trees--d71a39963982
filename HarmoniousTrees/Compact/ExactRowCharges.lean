module

public import HarmoniousTrees.Compact.ExactRelationTable

@[expose] public section

/-! Every row of the reserve relation table has zero charge. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

open CubeTransfers DigitTrades

noncomputable section

variable {d b n : ℕ} [NeZero n] {K W : Type*} [Fintype K] [DecidableEq K] [AddCommGroup W]

def exactRowSum (a : Cube d → ZMod n) (w : Cube d → K → ℤ) (input : Cube d → W)
    (digits : ℕ → Cube d → W) (coords : K → Cube d → W) : ExactRelationRow d b K → W
  | .inl x => input x - (∑ j : Fin b, (digit 2 (a x).val j.val : ℤ) • digits j x) -
    ∑ k, w x k • coords k x
  | .inr (.inl x) => ∑ j : Fin b, (digit 2 n j.val : ℤ) • digits j x
  | .inr (.inr (.inl (j,x))) => 2 • digits j x-digits (j.val+1) x
  | .inr (.inr (.inr (.inl (k,e)))) => coords k e.val.2-coords k e.val.1
  | .inr (.inr (.inr (.inr (j,e)))) => digits j e.val.2-digits j e.val.1

abbrev ExpandedCharge (n : ℕ) (K : Type*) := ZMod n × (K → ℤ)

def digitSymbol (j : ℕ) : ExpandedCharge n K := (2^j,0)

def integerSymbol (k : K) : ExpandedCharge n K := (0,fun l => if l=k then 1 else 0)

private theorem expanded_digit_value {x : ℕ} (hx : x < 2^b) :
    (∑ j : Fin b, (digit 2 x j.val : ℤ) • (digitSymbol j.val : ExpandedCharge n K)) =
      ((x : ZMod n),0) := by
  have hD := congrArg (fun x : ℤ => (x : ZMod n)) (digitSum hx)
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Nat.cast_ofNat] at hD
  apply Prod.ext
  · rw [Prod.fst_sum]
    change (∑ j : Fin b, (digit 2 x j.val : ℤ) • ((2 : ZMod n)^j.val)) = (x : ZMod n)
    simp only [zsmul_eq_mul,Int.cast_natCast]
    exact (Fin.sum_univ_eq_sum_range (fun j : ℕ => (digit 2 x j : ZMod n)*(2 : ZMod n)^j) b).trans
      (by simpa using hD)
  · rw [Prod.snd_sum]
    change (∑ j : Fin b, (digit 2 x j.val : ℤ) • (0 : K → ℤ)) = 0
    simp

private theorem expanded_coordinate_value (w : K → ℤ) :
    (∑ k, w k • (integerSymbol k : ExpandedCharge n K)) = (0,w) := by
  apply Prod.ext
  · rw [Prod.fst_sum]
    change (∑ k, w k • (0 : ZMod n)) = 0
    simp
  · rw [Prod.snd_sum]
    change (∑ k, w k • (fun l => if l=k then (1 : ℤ) else 0)) = w
    funext l
    simp only [Finset.sum_apply,Pi.smul_apply,zsmul_eq_mul,
      mul_ite,mul_one,mul_zero]
    simp

theorem exact_row_charge_zero (a : Cube d → ZMod n) (w : Cube d → K → ℤ)
    (hb : n < 2^b) (row : ExactRelationRow d b K) :
    exactRowSum a w (fun x => ((a x), w x)) (fun j _ => digitSymbol j) (fun k _ => integerSymbol k) row = 0 := by
  rcases row with x | x | ⟨j,x⟩ | ⟨k,e⟩ | ⟨j,e⟩
  · simp only [exactRowSum,expanded_digit_value ((a x).val_lt.trans hb),expanded_coordinate_value,
      ZMod.natCast_zmod_val,Prod.mk_sub_mk,sub_self,sub_zero]
  · rw [exactRowSum,expanded_digit_value hb,ZMod.natCast_self]
    rfl
  · apply Prod.ext
    · change (2 : ℕ) • ((2 : ZMod n)^j.val)-(2 : ZMod n)^(j.val+1)=0
      rw [two_nsmul,pow_succ']
      ring
    · change (2 : ℕ) • (0 : K → ℤ)-0=0
      simp
  · exact sub_self _
  · exact sub_self _

end

end HarmoniousTrees.CompactDense
