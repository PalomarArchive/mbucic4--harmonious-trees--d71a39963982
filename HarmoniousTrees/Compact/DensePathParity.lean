module

public import HarmoniousTrees.Compact.PathFinish
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! Pair the uncovered colors using the doubling equation required by the exceptional paths. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {n : ℕ} [NeZero n]

theorem exceptional_path_phase_exists (γ η : ZMod n)
    (hParity : n%2=0 → γ.val%2=η.val%2) :
    ∃ e : ZMod n, 2 • e = η-γ-6 := by
  let d : ℤ := (η.val : ℤ)-γ.val-6
  let shift : ℤ := if d%2=0 then 0 else n
  have hEven : (d+shift)%2=0 := by
    by_cases h : d%2=0
    · simp [shift,h]
    · have hN : (n : ℤ)%2=1 := by
        by_contra h'
        have he : n%2=0 := by omega
        have := hParity he
        apply h
        dsimp only [d]
        omega
      have hD : d%2=1 := by omega
      dsimp only [shift]
      rw [ite_eq_right h]
      omega
  have hRound : (2 : ℤ)*((d+shift)/2) = d+shift := by omega
  have hShift : (shift : ZMod n)=0 := by
    dsimp only [shift]
    split_ifs <;> simp
  refine ⟨(((d+shift)/2 : ℤ) : ZMod n),?_⟩
  have he := congrArg (fun x : ℤ => (x : ZMod n)) hRound
  simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_add,hShift,add_zero] at he
  rw [two_nsmul,← two_mul,he]
  simp [d]

private theorem ordinary_sum_no_wrap {x : ℕ} (hn : x<n) (h : 0<x) : (x : ZMod n) ≠ 0 := by
  intro he
  have hEq := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt hn,ZMod.val_zero] at hEq
  exact Nat.ne_of_gt h hEq

theorem order_exceptional_pair (hn : 20<n) (γ η : ZMod n) :
    η-γ ∉ ({2,6,10} : Finset (ZMod n)) ∨ γ-η ∉ ({2,6,10} : Finset (ZMod n)) := by
  by_contra! h
  obtain ⟨h1,h2⟩ := h
  simp only [mem_insert,mem_singleton] at h1 h2
  have hNo (x y : ℕ) (hX : x=2 ∨ x=6 ∨ x=10) (hY : y=2 ∨ y=6 ∨ y=10)
      (hx : η-γ=(x : ZMod n)) (hy : γ-η=(y : ZMod n)) : False := by
    have hZero : ((x+y : ℕ) : ZMod n) = 0 := by push_cast; rw [← hx,← hy]; abel
    have hx0 : 0 < x+y := by omega
    have hxN : x+y < n := by omega
    exact ordinary_sum_no_wrap hxN hx0 hZero
  rcases h1 with hx | hx | hx <;> rcases h2 with hy | hy | hy
  · exact hNo 2 2 (by decide) (by decide) hx hy
  · exact hNo 2 6 (by decide) (by decide) hx hy
  · exact hNo 2 10 (by decide) (by decide) hx hy
  · exact hNo 6 2 (by decide) (by decide) hx hy
  · exact hNo 6 6 (by decide) (by decide) hx hy
  · exact hNo 6 10 (by decide) (by decide) hx hy
  · exact hNo 10 2 (by decide) (by decide) hx hy
  · exact hNo 10 6 (by decide) (by decide) hx hy
  · exact hNo 10 10 (by decide) (by decide) hx hy

theorem exceptional_phase_separates (γ η e : ZMod n)
    (hGap : η-γ ∉ ({2,6,10} : Finset (ZMod n))) (hDouble : 2 • e=η-γ-6) :
    (2 : ℕ) • e ≠ 0 ∧ e ≠ 2 ∧ e ≠ -2 := by
  simp only [mem_insert,mem_singleton,not_or] at hGap
  refine ⟨fun h => hGap.2.1 ?_,fun h => hGap.2.2 ?_,fun h => hGap.1 ?_⟩
  · rw [h] at hDouble
    linear_combination -hDouble
  · rw [h,two_nsmul] at hDouble
    linear_combination -hDouble
  · rw [h,two_nsmul] at hDouble
    linear_combination -hDouble

end

end HarmoniousTrees.CompactDense
