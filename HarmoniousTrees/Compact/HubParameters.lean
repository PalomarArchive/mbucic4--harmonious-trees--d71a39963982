module

public import HarmoniousTrees.BoundedSkeletonResidues
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-! The floor and square-root choice of the two large hub labels. -/

namespace HarmoniousTrees.Compact

open scoped BigOperators

noncomputable section

structure HubParameters (H : ℕ) (u v C : ℝ) where
  A : ℤ
  B : ℤ
  t : ℤ
  A_pos : 0 < A
  B_gt : A < B
  t_pos : 0 < t
  small : (H : ℤ) * t < A
  coprime : IsCoprime A B
  displacement_pos : 0 < (B : ℝ) * v - (A : ℝ) * u - C * t
  displacement_le : (B : ℝ) * v - (A : ℝ) * u - C * t ≤ v
  avoids : ∀ k d : ℤ, |d| ≤ (H : ℤ) → B ≠ k * A + d * t

/-- A linear combination of a large integer and its square-root scale
does not lie in a fixed strictly positive bounded interval. -/
private theorem coefficient_avoid (a b L : ℝ) (hL : 0 < L) :
    ∃ N : ℕ, ∀ p t : ℕ, N ≤ t → t ^ 2 ≤ p →
      ¬ (0 < a * p + b * t ∧ a * p + b * t ≤ L) := by
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      exact ⟨0, by simp⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (L / |b|)
    refine ⟨N, fun p t ht _ hIn => ?_⟩
    have ht' : (N : ℝ) ≤ t := by exact_mod_cast ht
    have hAbs : L < |b * (t : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (t : ℝ)), mul_comm]
      exact (div_lt_iff₀ (abs_pos.mpr hb)).mp (hN.trans_le ht')
    have hPos : 0 < b * (t : ℝ) := by simpa using hIn.1
    rw [abs_of_pos hPos] at hAbs
    exact (not_le_of_gt hAbs) (by simpa using hIn.2)
  · have hAbsA : 0 < |a| := abs_pos.mpr ha
    obtain ⟨N, hN⟩ := exists_nat_gt ((|b| + L + 1) / |a|)
    refine ⟨N + 1, fun p t ht hpt hIn => ?_⟩
    have ht' : (N : ℝ) ≤ t := by exact_mod_cast (by omega : N ≤ t)
    have ht₁ : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
    have hpt' : (t : ℝ)^2 ≤ p := by exact_mod_cast hpt
    have hSlope := (div_lt_iff₀ hAbsA).mp (hN.trans_le ht')
    have hBig : |b| * (t : ℝ) + L < |a| * (p : ℝ) := by
      have hStrict := mul_lt_mul_of_pos_right hSlope (show 0 < (t : ℝ) by linarith)
      have hEnd := mul_le_mul_of_nonneg_left hpt' hAbsA.le
      have hConstant : L ≤ (L + 1) * (t : ℝ) := by
        nlinarith [mul_nonneg hL.le (show 0 ≤ (t : ℝ) - 1 by linarith)]
      nlinarith
    have hTriangle : |a * (p : ℝ)| ≤ |a * (p : ℝ) + b * (t : ℝ)| + |b * (t : ℝ)| := by
      calc
        _ = |(a * (p : ℝ) + b * (t : ℝ)) + -(b * (t : ℝ))| := by congr 1; ring
        _ ≤ _ := by simpa only [abs_neg] using abs_add_le (a * (p : ℝ) + b * (t : ℝ)) (-(b * (t : ℝ)))
    rw [abs_mul a, abs_mul b, abs_of_nonneg (by positivity : 0 ≤ (p : ℝ)),
      abs_of_nonneg (by positivity : 0 ≤ (t : ℝ)), abs_of_pos hIn.1] at hTriangle
    linarith [hIn.2]

/-- The manuscript's choice A prime, t = floor(sqrt A), and
B = 1 + floor((A*u+C*t)/v), with a uniform forbidden-collision margin. -/
theorem exists_hub_parameters (H : ℕ) {u v C : ℝ} (hv : 0 < v) (hu : v ≤ u)
    (hC : 0 ≤ C) : Nonempty (HubParameters H u v C) := by
  classical
  obtain ⟨K, hK⟩ := exists_nat_gt ((u + C) / v + 1)
  have hK' : u + C + v < (K : ℝ) * v := by
    have h := (div_lt_iff₀ hv).mp (show (u + C) / v < (K : ℝ) - 1 by linarith)
    linarith
  let candidates : Finset (ℤ × ℤ) :=
    (Finset.Icc 0 (K : ℤ)).product (Finset.Icc (-(H : ℤ)) (H : ℤ))
  choose threshold hThreshold using
    (fun q : ℤ × ℤ => coefficient_avoid ((q.1 : ℝ) * v - u) ((q.2 : ℝ) * v - C) v hv)
  let big := max (candidates.sup threshold) (H + 1)
  obtain ⟨p, hp, hPrime⟩ := Nat.exists_infinite_primes (big ^ 2)
  let t := p.sqrt
  let A : ℤ := p
  let B : ℤ := 1 + ⌊((A : ℝ) * u + C * (t : ℝ)) / v⌋
  have ht : big ≤ t := Nat.le_sqrt'.mpr hp
  have htp : t ^ 2 ≤ p := Nat.sqrt_le' _
  have htPos : 0 < t := by have h : H + 1 ≤ big := le_max_right _ _; omega
  have htA : t ≤ p := Nat.sqrt_le_self _
  have hA : 0 < A := by dsimp [A]; exact_mod_cast hPrime.pos
  have hSmall : (H : ℤ) * (t : ℤ) < A := by
    have ht' : H < t := by have h : H + 1 ≤ big := le_max_right _ _; omega
    have hOne : (H : ℤ) < t := by exact_mod_cast ht'
    have hTwo : (t : ℤ)^2 ≤ A := by dsimp [A]; exact_mod_cast htp
    have hPos : (0 : ℤ) < t := by exact_mod_cast htPos
    nlinarith [mul_lt_mul_of_pos_right hOne hPos]
  have hFloor := Int.floor_le (((A : ℝ) * u + C * (t : ℝ)) / v)
  have hCeil := Int.lt_floor_add_one (((A : ℝ) * u + C * (t : ℝ)) / v)
  have hLo : (A : ℝ) * u + C * (t : ℝ) < (B : ℝ) * v := by
    apply (div_lt_iff₀ hv).mp
    push_cast [B]
    linarith
  have hHi : (B : ℝ) * v ≤ (A : ℝ) * u + C * (t : ℝ) + v := by
    have hh := (le_div_iff₀ hv).mp hFloor
    push_cast [B]
    nlinarith
  have hBgt : A < B := by
    have ha' : (0 : ℝ) ≤ A := by exact_mod_cast hA.le
    have hd := mul_le_mul_of_nonneg_left hu ha'
    have hCt : 0 ≤ C * (t : ℝ) := by positivity
    have hh : (A : ℝ) * v < (B : ℝ) * v := by linarith
    exact_mod_cast (mul_lt_mul_iff_of_pos_right hv).mp hh
  have hBupper : B < (K : ℤ) * A := by
    have htn : (t : ℝ) ≤ (A : ℝ) := by dsimp [A]; exact_mod_cast htA
    have hAn : (1 : ℝ) ≤ A := by exact_mod_cast (show 1 ≤ A by omega)
    have hLeft : C * (t : ℝ) ≤ C * (A : ℝ) := mul_le_mul_of_nonneg_left htn hC
    have hCst : v ≤ (A : ℝ) * v := by nlinarith [mul_nonneg (show 0 ≤ (A : ℝ) - 1 by linarith) hv.le]
    have hScaled := mul_lt_mul_of_pos_left hK' (show 0 < (A : ℝ) by linarith)
    have hComp : (B : ℝ) * v < ((K : ℝ) * (A : ℝ)) * v := by nlinarith
    exact_mod_cast (mul_lt_mul_iff_of_pos_right hv).mp hComp
  have hAvoid (k d : ℤ) (hd : |d| ≤ (H : ℤ)) : B ≠ k * A + d * (t : ℤ) := by
    intro hEq
    have hAbs : |d * (t : ℤ)| < A := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (t : ℤ))]
      exact (mul_le_mul_of_nonneg_right hd (by positivity)).trans_lt hSmall
    obtain ⟨hdLo,hdHi⟩ := abs_lt.mp hAbs
    have hk₀ : 0 ≤ k := by
      by_contra! h
      have hkA := mul_nonpos_of_nonpos_of_nonneg h.le hA.le
      linarith
    have hk₁ : k ≤ (K : ℤ) := by
      by_contra! h
      have hh := mul_le_mul_of_nonneg_right (show (K : ℤ) + 1 ≤ k by omega) hA.le
      nlinarith
    have hq : (k,d) ∈ candidates :=
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk₀,hk₁⟩, Finset.mem_Icc.mpr (abs_le.mp hd)⟩
    have hThresh : threshold (k,d) ≤ t :=
      ((Finset.le_sup hq).trans (le_max_left _ _)).trans ht
    have heCast : (B : ℝ) = (k : ℝ) * A + (d : ℝ) * (t : ℝ) := by exact_mod_cast hEq
    apply hThreshold (k,d) p t hThresh htp
    change 0 < ((k : ℝ) * v - u) * (A : ℝ) + ((d : ℝ) * v - C) * (t : ℝ) ∧
      ((k : ℝ) * v - u) * (A : ℝ) + ((d : ℝ) * v - C) * (t : ℝ) ≤ v
    constructor <;> rw [heCast] at hLo hHi <;> nlinarith
  have hNot : ¬ A ∣ B := by
    rintro ⟨k,hk⟩
    exact hAvoid k 0 (by simp) (by simpa [mul_comm] using hk)
  have hBpos : 0 < B := hA.trans hBgt
  have hCoprime : IsCoprime A B := by
    have hcast := Int.toNat_of_nonneg hBpos.le
    rw [← hcast]
    apply Nat.isCoprime_iff_coprime.mpr
    apply hPrime.coprime_iff_not_dvd.mpr
    intro h
    apply hNot
    rw [← hcast]
    dsimp [A]
    exact_mod_cast h
  exact ⟨⟨A,B,t,hA,hBgt,by exact_mod_cast htPos,hSmall,hCoprime,
    by push_cast; linarith,by push_cast; linarith,hAvoid⟩⟩

end

end HarmoniousTrees.Compact
