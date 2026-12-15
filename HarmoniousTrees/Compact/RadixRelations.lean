module

public import HarmoniousTrees.DistributedTrades

@[expose] public section

/-! Local radix relations for the palette trade reserve. -/

namespace HarmoniousTrees.Compact

open Finset DigitTrades DistributedTrades CubeTransfers

variable {V : Type*} [Fintype V] [DecidableEq V] {n base D : ℕ} [NeZero n]

private theorem abs_int_digit_le (hBase : 0 < base) (x j : ℕ) :
    |(digit base x j : ℤ)| ≤ (base : ℤ) - 1 := by
  rw [abs_of_nonneg (Int.natCast_nonneg _)]
  have hLt : digit base x j < base := Nat.mod_lt _ hBase
  omega

def radixResidual (base : ℕ) (a : V → ZMod n) (selected modulus : V → ℤ)
    (carry : ℕ → V → ℤ) (j : ℕ) (x : V) : ℤ :=
  -(selected x * (digit base (a x).val j : ℤ)) + modulus x * (digit base n j : ℤ) +
    base * carry (j + 1) x - carry j x

/-- A zero cyclic displacement can be made formally zero across the digits,
with bounded carries and at most one modulus relation at each site. -/
theorem radix_relation_residuals (hBase : 2 ≤ base) (hD : n < base ^ D)
    (a : V → ZMod n) (selected : V → ℤ) (hSelected : ∀ x, |selected x| ≤ 1)
    (hZero : ∑ x, (selected x : ZMod n) * a x = 0) :
    ∃ (modulus : V → ℤ) (carry : ℕ → V → ℤ),
      (∀ x, |modulus x| ≤ 1) ∧ (∀ j x, |carry j x| ≤ 2) ∧
      (∀ x, carry 0 x = 0 ∧ carry D x = 0) ∧
      ∀ j < D, (∀ x, |radixResidual base a selected modulus carry j x| ≤ 4 * (base : ℤ)) ∧
        (∑ x, radixResidual base a selected modulus carry j x) = 0 := by
  classical
  let H : ℤ := Fintype.card V
  let total : ℤ := ∑ x, selected x * ((a x).val : ℤ)
  have hTotal : (total : ZMod n) = 0 := by
    simpa only [total, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] using hZero
  obtain ⟨u, hU⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd total n).mp hTotal
  have hMu : |u| ≤ H := by
    have hAbs : |total| ≤ H * n := calc
      _ ≤ ∑ x, |selected x * ((a x).val : ℤ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : V, (n : ℤ) := by
        apply sum_le_sum
        intro x _
        have hVal : ((a x).val : ℤ) ≤ n := by exact_mod_cast (a x).val_lt.le
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        simpa only [one_mul] using mul_le_mul (hSelected x) hVal (Int.natCast_nonneg _) (by norm_num)
      _ = _ := by simp [H]
    rw [hU, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)] at hAbs
    exact le_of_mul_le_mul_left (by simpa only [mul_comm] using hAbs)
      (by exact_mod_cast NeZero.pos n : (0 : ℤ) < n)
  let W (j : ℕ) := (∑ x, selected x * (digit base (a x).val j : ℤ)) - u * (digit base n j : ℤ)
  have hBasePos : 0 < base := by omega
  have hBaseInt : (2 : ℤ) ≤ base := by exact_mod_cast hBase
  have hDigit {m : ℤ} (hm : |m| ≤ 1) (x j : ℕ) :
      |m * (digit base x j : ℤ)| ≤ (base : ℤ) - 1 := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hm (abs_int_digit_le hBasePos x j) (abs_nonneg _) (by norm_num)
  have hW (j : ℕ) : |W j| ≤ (2 * H) * ((base : ℤ) - 1) := by
    have hA : |∑ x, selected x * (digit base (a x).val j : ℤ)| ≤ H * ((base : ℤ) - 1) := by
      calc
        _ ≤ ∑ x, |selected x * (digit base (a x).val j : ℤ)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x : V, ((base : ℤ) - 1) := sum_le_sum (fun x _ => hDigit (hSelected x) (a x).val j)
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
    have hU' : |u * (digit base n j : ℤ)| ≤ H * ((base : ℤ) - 1) := by
      rw [abs_mul]
      exact mul_le_mul hMu (abs_int_digit_le hBasePos n j) (abs_nonneg _) (by positivity : 0 ≤ H)
    dsimp only [W]
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
  have hWZero : (∑ j ∈ range D, W j * (base : ℤ) ^ j) = 0 := by
    simp only [W, sub_mul, sum_sub_distrib, sum_mul, mul_assoc, ← mul_sum]
    rw [digitSum hD, sum_comm]
    have hReorder (x : V) : selected x * (∑ j ∈ range D,
        (digit base (a x).val j : ℤ) * (base : ℤ) ^ j) = selected x * ((a x).val : ℤ) := by
      rw [digitSum ((a x).val_lt.trans hD)]
    simp_rw [← mul_sum, hReorder]
    change total - u * n = 0
    rw [hU]
    ring
  obtain ⟨T, hT₀, hTD, hStep, hT⟩ := boundedSignedCarry hBaseInt D
    (H := 2 * H) (by positivity) W (fun j _ => hW j) hWZero
  obtain ⟨modulus, hMod, hModSum⟩ := signed_bounded_sum_exists (univ : Finset V)
    (A := 1) (target := u) (by norm_num) (by simpa [H] using hMu)
  have hDistrib (j : ℕ) (hj : j ≤ D) := signed_bounded_sum_exists (univ : Finset V)
    (A := 2) (target := T j) (by norm_num) (by simpa [H, mul_comm] using hT j hj)
  choose allCarries hBound hSum using hDistrib
  let carry (j : ℕ) : V → ℤ := if h : 0 < j ∧ j < D then allCarries j (by omega) else 0
  have hCarrySum (j : ℕ) (hj : j ≤ D) : (∑ x, carry j x) = T j := by
    by_cases h : 0 < j ∧ j < D
    · simpa only [carry, dite_eq_left h] using hSum j hj
    · have hEnd : j = 0 ∨ j = D := by omega
      rcases hEnd with rfl | rfl
      · simp [carry, hT₀]
      · simp [carry, hTD]
  have hCarry (j : ℕ) (x : V) : |carry j x| ≤ 2 := by
    by_cases h : 0 < j ∧ j < D
    · simpa only [carry, dite_eq_left h] using hBound j (by omega) x (mem_univ x)
    · simp [carry, h]
  refine ⟨modulus, carry, fun x => hMod x (mem_univ _), hCarry, fun x => by simp [carry], ?_⟩
  intro j hj
  constructor
  · intro x
    have hA := abs_le.mp (hDigit (hSelected x) (a x).val j)
    have hB := abs_le.mp (hDigit (hMod x (mem_univ x)) n j)
    have hC := abs_le.mp (hCarry (j + 1) x)
    have hD' := abs_le.mp (hCarry j x)
    apply abs_le.mpr
    unfold radixResidual
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hC.1 (show 0 ≤ (base : ℤ) by positivity)],
      by nlinarith [mul_le_mul_of_nonneg_left hC.2 (show 0 ≤ (base : ℤ) by positivity)]⟩
  · simp only [radixResidual, sum_sub_distrib, sum_add_distrib, sum_neg_distrib,
      ← sum_mul, ← mul_sum, hModSum, hCarrySum j hj.le, hCarrySum (j + 1) hj]
    have hEq := hStep j hj
    dsimp only [W] at hEq
    linarith

def radixRelationSum (base D : ℕ) (a : V → ZMod n) (selected modulus : V → ℤ)
    (carry digits : ℕ → V → ℤ) (input coord : V → ℤ) (x : V) : ℤ :=
  selected x * (input x - (∑ j ∈ range D, (digit base (a x).val j : ℤ) * digits j x) - coord x) +
  modulus x * (∑ j ∈ range D, (digit base n j : ℤ) * digits j x) +
  ∑ j ∈ range D, carry (j + 1) x * ((base : ℤ) * digits j x - digits (j + 1) x)

omit [Fintype V] [DecidableEq V] [NeZero n] in
private theorem radixRelationSum_expand (a : V → ZMod n) (selected modulus : V → ℤ)
    (carry digits : ℕ → V → ℤ) (input coord : V → ℤ) (x : V)
    (h₀ : carry 0 x = 0) (hD : carry D x = 0) :
    radixRelationSum base D a selected modulus carry digits input coord x =
      selected x * input x + -(selected x) * coord x +
        ∑ j ∈ range D, radixResidual base a selected modulus carry j x * digits j x := by
  have hCarry := carryWeight (base : ℤ) D (fun j => carry j x) (fun j => digits j x)
  simp only [h₀, hD, zero_mul, add_zero, sub_zero] at hCarry
  unfold radixRelationSum
  rw [← hCarry]
  simp only [radixResidual, sub_mul, add_mul, neg_mul, sum_sub_distrib, sum_add_distrib,
    sum_neg_distrib, mul_assoc, ← mul_sum]
  ring

/-- Bounded choices of local relations and cube exchanges make every selected
input's original coefficient survive, with all auxiliary coefficients cancelling. -/
theorem palette_radix_relation_selection {dim : ℕ} (hBase : 2 ≤ base) (hD : n < base ^ D)
    (a : Cube dim → ZMod n) (selected : Cube dim → ℤ) (hSelected : ∀ x, |selected x| ≤ 1)
    (hCyclic : ∑ x, (selected x : ZMod n) * a x = 0) (hCount : ∑ x, selected x = 0) :
    ∃ (modulus : Cube dim → ℤ) (carry : ℕ → Cube dim → ℤ)
      (digitEx : ℕ → Cube dim → Cube dim → ℤ) (coordEx : Cube dim → Cube dim → ℤ),
      (∀ x, |modulus x| ≤ 1) ∧ (∀ j x, |carry j x| ≤ 2) ∧ (∀ x, carry D x = 0) ∧
      (∀ j < D, ExchangeBounds (4 * (base : ℤ)) (digitEx j)) ∧ ExchangeBounds 1 coordEx ∧
      ∀ (input coord : Cube dim → ℤ) (digits : ℕ → Cube dim → ℤ),
        (∑ x, radixRelationSum base D a selected modulus carry digits input coord x) =
          (∑ x, selected x * input x) +
            (∑ x, ∑ y, coordEx x y * (coord x - coord y)) +
            ∑ j ∈ range D, ∑ x, ∑ y, digitEx j x y * (digits j x - digits j y) := by
  classical
  obtain ⟨modulus, carry, hMod, hCarry, hEnd, hResidual⟩ :=
    radix_relation_residuals hBase hD a selected hSelected hCyclic
  obtain ⟨coordEx, hCoordCap, hCoordEdge, hCoordDir, hCoord⟩ := cube_exchange dim
    (fun x => -selected x) (A := 1) (by decide) (fun x => by simpa only [abs_neg] using hSelected x)
    (by simp [hCount])
  have hDig (j : ℕ) (hj : j < D) := cube_exchange dim (radixResidual base a selected modulus carry j)
    (A := 4 * (base : ℤ)) (by positivity) (hResidual j hj).1 (hResidual j hj).2
  choose ex hCap hEdge hDir hApply using hDig
  let digitEx (j : ℕ) := if hj : j < D then ex j hj else fun _ _ => 0
  refine ⟨modulus, carry, digitEx, coordEx, hMod, hCarry, fun x => (hEnd x).2, ?_,
    ⟨hCoordCap, hCoordEdge, hCoordDir⟩, ?_⟩
  · intro j hj
    simpa only [ExchangeBounds, digitEx, dite_eq_left hj] using
      And.intro (hCap j hj) (And.intro (hEdge j hj) (hDir j hj))
  · intro input coord digits
    have hExpand (x : Cube dim) :=
      radixRelationSum_expand (base := base) a selected modulus carry digits input coord x (hEnd x).1 (hEnd x).2
    have hDigitSum : (∑ x, ∑ j ∈ range D, radixResidual base a selected modulus carry j x * digits j x) =
        ∑ j ∈ range D, ∑ x, ∑ y, digitEx j x y * (digits j x - digits j y) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      simpa only [digitEx, dite_eq_left hj'] using (hApply j hj' (digits j)).symm
    simp_rw [hExpand, sum_add_distrib]
    rw [hCoord, hDigitSum]

end HarmoniousTrees.Compact
