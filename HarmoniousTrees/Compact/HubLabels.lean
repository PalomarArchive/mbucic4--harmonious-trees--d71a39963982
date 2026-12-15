module

public import HarmoniousTrees.Compact.HubParameters
public import Mathlib.Data.Int.ModEq

@[expose] public section

/-! Distinct vertex and pair-sum labels in the compact hub palette. -/

namespace HarmoniousTrees.Compact

open BoundedSkeletonResidues
open scoped BigOperators

structure HubExpression (s : ℕ) where
  negativeHub : Bool
  positiveHub : Bool
  ordinary : Option (BinaryCode s)

namespace HubExpression

def dyadic {s : ℕ} : Option (BinaryCode s) → ℕ
  | none => 0
  | some c => c.value

theorem dyadic_lt {s : ℕ} (c : Option (BinaryCode s)) : dyadic c < 2 ^ s := by
  cases c with
  | none => exact Nat.two_pow_pos _
  | some c => exact c.bounds.2

theorem dyadic_injective (s : ℕ) : Function.Injective (dyadic (s := s)) := by
  rintro (_ | x) (_ | y) h
  · rfl
  · exact (y.bounds.1.ne' h.symm).elim
  · exact (x.bounds.1.ne' h).elim
  · exact congrArg Option.some (BinaryCode.value_injective s h)

def flag (b : Bool) : ℤ := if b then 1 else 0

def eval {s : ℕ} (A B t : ℤ) (x : HubExpression s) : ℤ :=
  flag x.positiveHub * B - flag x.negativeHub * A - (dyadic x.ordinary : ℤ) * t

private theorem difference_bound {s : ℕ} (x y : HubExpression s) :
    |(dyadic y.ordinary : ℤ) - (dyadic x.ordinary : ℤ)| ≤ ((2 ^ s : ℕ) : ℤ) := by
  have hx : (dyadic x.ordinary : ℤ) < ((2 ^ s : ℕ) : ℤ) := by exact_mod_cast dyadic_lt x.ordinary
  have hy : (dyadic y.ordinary : ℤ) < ((2 ^ s : ℕ) : ℤ) := by exact_mod_cast dyadic_lt y.ordinary
  exact abs_le.mpr ⟨by omega,by omega⟩

private theorem small_dyadic_difference {s : ℕ} {u v C : ℝ}
    (p : HubParameters (2^s) u v C) (x y : HubExpression s) :
    |((dyadic y.ordinary : ℤ) - (dyadic x.ordinary : ℤ)) * p.t| < p.A := by
  rw [abs_mul,abs_of_pos p.t_pos]
  exact (mul_le_mul_of_nonneg_right (difference_bound x y) p.t_pos.le).trans_lt p.small

private theorem multiple_eq_zero_of_small {A z k : ℤ} (hA : 0 < A)
    (hz : |z| < A) (hEq : z = A * k) : z = 0 := by
  by_cases hk : k = 0
  · simp [hk] at hEq
    exact hEq
  · rw [hEq,abs_mul,abs_of_pos hA] at hz
    have hk' : 1 ≤ |k| := by have h := abs_pos.mpr hk; omega
    have h := mul_le_mul_of_nonneg_left hk' hA.le
    rw [mul_one] at h
    exact (not_lt_of_ge h hz).elim

private theorem unique_multiple_between {B z k : ℤ} (hB : 0 < B)
    (h₁ : 0 < z) (h₂ : z < 2 * B) (he : z = B * k) : z = B := by
  have hk₁ : 0 < k := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos hB.le h
    linarith
  have hk₂ : k < 2 := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left h hB.le
    nlinarith
  have hk : k = 1 := by omega
  simpa [hk] using he

theorem mod_A_class {s : ℕ} {u v C : ℝ} (p : HubParameters (2^s) u v C)
    {x y : HubExpression s} (h : eval p.A p.B p.t x ≡ eval p.A p.B p.t y [ZMOD p.A]) :
    x.positiveHub = y.positiveHub ∧ x.ordinary = y.ordinary := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h
  let d : ℤ := (dyadic y.ordinary : ℤ) - (dyadic x.ordinary : ℤ)
  let k' : ℤ := k + flag y.negativeHub - flag x.negativeHub
  have hD : |d| ≤ ((2 ^ s : ℕ) : ℤ) := difference_bound x y
  have hSmall : |d * p.t| < p.A := small_dyadic_difference p x y
  have hLinear : (flag y.positiveHub - flag x.positiveHub) * p.B - d * p.t = p.A * k' := by
    unfold eval at hk
    dsimp [d,k']
    linear_combination hk
  have hFlag : x.positiveHub = y.positiveHub := by
    cases hx : x.positiveHub <;> cases hy : y.positiveHub
    · rfl
    · simp [hx,hy,flag] at hLinear
      exact (p.avoids k' d hD (by linarith)).elim
    · simp [hx,hy,flag] at hLinear
      exact (p.avoids (-k') (-d) (by simpa using hD) (by nlinarith)).elim
    · rfl
  rw [hFlag,sub_self,zero_mul,zero_sub] at hLinear
  have hZero : -(d * p.t) = 0 :=
    multiple_eq_zero_of_small p.A_pos (by simpa using hSmall) hLinear
  have hd₀ : d = 0 := by
    simpa [p.t_pos.ne'] using hZero
  refine ⟨hFlag,dyadic_injective _ ?_⟩
  exact_mod_cast (show (dyadic x.ordinary : ℤ) = (dyadic y.ordinary : ℤ) by dsimp [d] at hd₀; omega)

theorem mod_B_class {s : ℕ} {u v C : ℝ} (p : HubParameters (2^s) u v C)
    {x y : HubExpression s} (h : eval p.A p.B p.t x ≡ eval p.A p.B p.t y [ZMOD p.B]) :
    x.negativeHub = y.negativeHub ∧ x.ordinary = y.ordinary := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h
  let d : ℤ := (dyadic y.ordinary : ℤ) - (dyadic x.ordinary : ℤ)
  let k' : ℤ := k - flag y.positiveHub + flag x.positiveHub
  have hD : |d| ≤ ((2 ^ s : ℕ) : ℤ) := difference_bound x y
  have hSmall : |d * p.t| < p.A := small_dyadic_difference p x y
  obtain ⟨hLo,hHi⟩ := abs_lt.mp hSmall
  have hB := p.A_pos.trans p.B_gt
  have hAB := p.B_gt
  have hLinear : (flag x.negativeHub - flag y.negativeHub) * p.A - d * p.t = p.B * k' := by
    unfold eval at hk
    dsimp [d,k']
    linear_combination hk
  have hFlag : x.negativeHub = y.negativeHub := by
    cases hx : x.negativeHub <;> cases hy : y.negativeHub
    · rfl
    · simp [hx,hy,flag] at hLinear
      have he : p.A + d * p.t = p.B * (-k') := by nlinarith
      have hDiv := unique_multiple_between hB (by linarith : 0 < p.A + d * p.t)
        (by linarith) he
      exact (p.avoids 1 d hD (by simpa using hDiv.symm)).elim
    · simp [hx,hy,flag] at hLinear
      have hDiv := unique_multiple_between hB (by linarith : 0 < p.A - d * p.t) (by linarith) hLinear
      exact (p.avoids 1 (-d) (by simpa using hD) (by simpa [sub_eq_add_neg] using hDiv.symm)).elim
    · rfl
  rw [hFlag,sub_self,zero_mul,zero_sub] at hLinear
  have hZero : -(d * p.t) = 0 :=
    multiple_eq_zero_of_small hB (by simpa using hSmall.trans p.B_gt) hLinear
  have hd₀ : d = 0 := by
    simpa [p.t_pos.ne'] using hZero
  refine ⟨hFlag,dyadic_injective _ ?_⟩
  exact_mod_cast (show (dyadic x.ordinary : ℤ) = (dyadic y.ordinary : ℤ) by dsimp [d] at hd₀; omega)

theorem eval_injective {s : ℕ} {u v C : ℝ} (p : HubParameters (2^s) u v C) :
    Function.Injective (eval (s := s) p.A p.B p.t) := by
  intro x y h
  have hA := mod_A_class p (show eval p.A p.B p.t x ≡ eval p.A p.B p.t y [ZMOD p.A] by rw [h])
  have hB := mod_B_class p (show eval p.A p.B p.t x ≡ eval p.A p.B p.t y [ZMOD p.B] by rw [h])
  cases x
  cases y
  congr
  · exact hB.1
  · exact hA.1
  · exact hA.2

end HubExpression

noncomputable def dyadicWeight {s : ℕ} (weights : Fin s → ℝ) : ℝ :=
  ∑ i, ((2 : ℝ)^i.val) * weights i

structure HubPalette (s : ℕ) (g u v : ℝ) (weights : Fin s → ℝ) where
  parameters : HubParameters (2^s) u v (dyadicWeight weights)
  largest : v ≤ g

namespace HubPalette

variable {s : ℕ} {g u v : ℝ} {weights : Fin s → ℝ} (P : HubPalette s g u v weights)

def ordinaryLabel (i : Fin s) : ℤ := -((2 : ℤ)^i.val) * P.parameters.t

theorem ordinary_range (i : Fin s) :
    -P.parameters.A < P.ordinaryLabel i ∧ P.ordinaryLabel i < 0 := by
  have hPow : (2 : ℤ)^i.val ≤ ((2 ^ s : ℕ) : ℤ) := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) i.isLt.le
    exact_mod_cast h
  have h₁ := (mul_le_mul_of_nonneg_right hPow P.parameters.t_pos.le).trans_lt P.parameters.small
  have h₂ : 0 < (2 : ℤ)^i.val * P.parameters.t := mul_pos (by positivity) P.parameters.t_pos
  unfold ordinaryLabel
  rw [neg_mul]
  omega

theorem displacement :
    let W := (P.parameters.B : ℝ) * v - (P.parameters.A : ℝ) * u +
      ∑ i, (P.ordinaryLabel i : ℝ) * weights i
    0 < W ∧ W ≤ v ∧ v ≤ g := by
  have hSum : (∑ i, (P.ordinaryLabel i : ℝ) * weights i) =
      -dyadicWeight weights * (P.parameters.t : ℝ) := by
    let scale : ℝ := P.parameters.t
    change _ = -dyadicWeight weights * scale
    unfold dyadicWeight
    rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [ordinaryLabel, scale]
    push_cast
    ring
  dsimp
  rw [hSum]
  exact ⟨by linarith [P.parameters.displacement_pos],by linarith [P.parameters.displacement_le],P.largest⟩

end HubPalette

theorem exists_hub_palette {s : ℕ} {g u v : ℝ} (weights : Fin s → ℝ)
    (hv : 0 < v) (hu : v ≤ u) (hg : u ≤ g) (hWeights : ∀ i, 0 ≤ weights i) :
    Nonempty (HubPalette s g u v weights) := by
  obtain ⟨p⟩ := exists_hub_parameters (2^s) hv hu
    (C := dyadicWeight weights) (Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) (hWeights i)))
  exact ⟨⟨p,hu.trans hg⟩⟩

end HarmoniousTrees.Compact
