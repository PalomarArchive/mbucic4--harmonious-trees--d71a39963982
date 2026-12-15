module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic

@[expose] public section

/-! Round all star-block quotas using integer prefix cuts. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

variable {k : ℕ}

def starPrefix (demand : Fin k → ℕ) (j : ℕ) : ℕ :=
  ∑ i, if i.val < j then demand i else 0

def starCut (n : ℕ) (demand : Fin k → ℕ) (j : ℕ) : ℕ :=
  n*starPrefix demand j/(∑ i, demand i)

theorem starPrefix_monotone (demand : Fin k → ℕ) : Monotone (starPrefix demand) := by
  intro x y h
  apply sum_le_sum
  intro i _
  split_ifs with hx hy
  · rfl
  · exact (hy (hx.trans_le h)).elim
  · exact Nat.zero_le _
  · rfl

theorem starCut_monotone (n : ℕ) (demand : Fin k → ℕ) : Monotone (starCut n demand) :=
  fun _ _ h => Nat.div_le_div_right (Nat.mul_le_mul_left n (starPrefix_monotone demand h))

@[simp] theorem starCut_zero (n : ℕ) (demand : Fin k → ℕ) : starCut n demand 0 = 0 := by
  simp [starCut,starPrefix]

theorem starCut_end (n : ℕ) (demand : Fin k → ℕ) (hPositive : 0 < ∑ i, demand i) :
    starCut n demand k = n := by
  have hPrefix : starPrefix demand k = ∑ i, demand i := by simp [starPrefix]
  rw [starCut,hPrefix,Nat.mul_div_cancel _ hPositive]

theorem starPrefix_succ (demand : Fin k → ℕ) (i : Fin k) :
    starPrefix demand (i.val+1) = starPrefix demand i.val + demand i := by
  have hStep (j : Fin k) : (if j.val < i.val+1 then demand j else 0) =
      (if j.val < i.val then demand j else 0)+(if j=i then demand i else 0) := by
    by_cases he : j=i
    · subst j
      simp
    · have hne : j.val ≠ i.val := fun h => he (Fin.ext h)
      have hLt : j.val < i.val+1 ↔ j.val < i.val := by omega
      simp [hLt,he]
  unfold starPrefix
  simp_rw [hStep]
  rw [sum_add_distrib]
  simp

theorem starCut_quota_error (n : ℕ) (demand : Fin k → ℕ) (hPositive : 0 < ∑ i, demand i) (i : Fin k) :
    |(((starCut n demand (i.val+1)-starCut n demand i.val)*(∑ j, demand j) : ℕ) : ℤ)-
      (n : ℤ)*demand i| < ((∑ j, demand j : ℕ) : ℤ) := by
  let N := ∑ j, demand j
  let x := n*starPrefix demand i.val
  let y := n*starPrefix demand (i.val+1)
  have hY : y=x+n*demand i := by dsimp only [x,y]; rw [starPrefix_succ,Nat.mul_add]
  have hx := Nat.mod_add_div x N
  have hy := Nat.mod_add_div y N
  have hxLt := Nat.mod_lt x hPositive
  have hyLt := Nat.mod_lt y hPositive
  change x%N < N at hxLt
  change y%N < N at hyLt
  have hCuts := starCut_monotone n demand (show i.val ≤ i.val+1 by omega)
  change x/N ≤ y/N at hCuts
  have hNat : (y/N-x/N)*N + y%N = x%N+n*demand i := by
    rw [Nat.sub_mul,mul_comm (y/N),mul_comm (x/N)]
    have hMul := Nat.mul_le_mul_left N hCuts
    omega
  have hInt : (((y/N-x/N)*N : ℕ) : ℤ) - (n : ℤ)*demand i = (x%N : ℕ)-(y%N : ℕ) := by
    exact sub_eq_sub_iff_add_eq_add.mpr (by exact_mod_cast hNat)
  change |(((y/N-x/N)*N : ℕ) : ℤ)-(n : ℤ)*demand i| < (N : ℤ)
  rw [hInt,abs_lt]
  exact ⟨by omega,by omega⟩

end HarmoniousTrees.CompactDense
