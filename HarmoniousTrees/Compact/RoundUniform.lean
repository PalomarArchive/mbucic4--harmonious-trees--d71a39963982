module

public import HarmoniousTrees.Compact.RoundBounds

@[expose] public section

/-! Uniform numerical bounds for all rounds at one layer. The bound
depends on how many earlier sites are occupied, while shifts still use
the labels fixed before the layer. -/

namespace HarmoniousTrees.Compact.IntegralClosing

open RootedChains TwoRootedChains ClosingLayout

variable {g : Fin 3 → ClosingGroup} {ordinary : List ℤ} {negative : Fin 3 → List ℤ}
  {S : Finset ℤ} {aHub bHub : ℤ} (Q : IntegralClosing g ordinary negative S aHub bHub)

def uniformCoordinateCap (M : ℕ) (H : ℤ) (occupied : ℕ) : ℤ :=
  ((M:ℤ)+2)*H+(M:ℤ)^3*((2*M*(M+occupied)+1 : ℕ) : ℤ)

theorem uniform_coordinate_bound {M : ℕ} {H : ℤ}
    (hCoeffs : ∀ i, (g i).terminal.coeff.1 ≤ M ∧ (g i).terminal.coeff.2 ≤ M)
    (hOffset : ∀ i, |ClosingLayout.C g i| ≤ H)
    (hCard : Fintype.card (SignedSite g (closingOffsets ordinary Q.capacity) negative) ≤ M) :
    ∀ i, |Q.coordinates i| ≤ uniformCoordinateCap M H S.card := by
  let n := Fintype.card (SignedSite g (closingOffsets ordinary Q.capacity) negative)
  have hH := (abs_nonneg _).trans (hOffset 0)
  have hM : (0:ℤ) ≤ M := by positivity
  have hB (i : Fin 3) : ClosingLayout.B g i ≤ (M:ℤ) := by
    unfold ClosingLayout.B
    exact_mod_cast (hCoeffs i).2
  have hA (i : Fin 3) : ClosingLayout.A g i ≤ (M:ℤ) := by
    unfold ClosingLayout.A
    exact_mod_cast (hCoeffs i).1
  have hC : |ClosingLayout.A g 2 * ClosingLayout.C g 1| ≤ (M:ℤ)*H := by
    rw [abs_mul,abs_of_nonneg (by unfold ClosingLayout.A; positivity)]
    exact mul_le_mul (hA 2) (hOffset 1) (abs_nonneg _) hM
  have hThree : scale g ≤ (M:ℤ)^3 := by
    rw [scale,pow_succ,pow_two]
    exact mul_le_mul (mul_le_mul (hB 0) (hB 1) (B_pos _ _).le hM) (hB 2)
      (B_pos _ _).le (by positivity)
  have hf : (2*n*(n+S.card)+1 : ℕ) ≤ 2*M*(M+S.card)+1 := by
    apply Nat.add_le_add_right
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hCard) (Nat.add_le_add_right hCard _)
  have hTerm : scale g * ((2*n*(n+S.card)+1 : ℕ) : ℤ) ≤
      (M:ℤ)^3 * ((2*M*(M+S.card)+1 : ℕ) : ℤ) :=
    mul_le_mul hThree (by exact_mod_cast hf) (by positivity) (by positivity)
  intro i
  have hh := Q.coordinate_bound i
  change |Q.coordinates i| ≤ |ClosingLayout.A g 2*ClosingLayout.C g 1|+
    |ClosingLayout.C g 2|+|ClosingLayout.C g 1|+scale g*((2*n*(n+S.card)+1 : ℕ) : ℤ) at hh
  unfold uniformCoordinateCap
  linarith [hOffset 1,hOffset 2]

theorem uniform_input_bound {M : ℕ} {H C : ℤ}
    (hC : ∀ i, |Q.coordinates i| ≤ C) (hH : 0 ≤ H)
    (hLength : ordinary.length ≤ M) (hShifts : ∀ a ∈ ordinary, |a| ≤ H) :
    ∀ i, |Q.input i| ≤ C+(M:ℤ)*H := by
  intro i
  have hR := abs_output_le (w := 0) hShifts
  rw [abs_zero,zero_add] at hR
  have hLen : (ordinary.length : ℤ) ≤ M := by exact_mod_cast hLength
  have hBound := hR.trans (mul_le_mul_of_nonneg_right hLen hH)
  have hOff : |inputOffset (output Int.add 0 ordinary) i| ≤ (M:ℤ)*H := by
    fin_cases i
    · exact hBound
    · simp [inputOffset]
      positivity
    · simp [inputOffset]
      positivity
  exact (abs_add_le _ _).trans (add_le_add (hC i) hOff)

theorem uniform_parameter_bound {M : ℕ} {C W H : ℤ}
    (hCoeffs : ∀ i, (g i).terminal.coeff.1 ≤ M ∧ (g i).terminal.coeff.2 ≤ M)
    (hOffset : ∀ i, |ClosingLayout.C g i| ≤ H)
    (hCoordinate : ∀ i, |Q.coordinates i| ≤ C) (hInput : ∀ i, |Q.input i| ≤ W) :
    ∀ i, |Q.parameters i| ≤ C+(M:ℤ)+(M:ℤ)*W+H := by
  intro i
  have hDef : |Q.deficit| ≤ (M:ℤ) := by
    rw [abs_of_nonneg Q.deficit_nonneg]
    exact Q.deficit_lt.le.trans (by unfold ClosingLayout.B; exact_mod_cast (hCoeffs 0).2)
  have hOut : |outputOffset Q.deficit i| ≤ (M:ℤ) := by
    fin_cases i <;> simp [outputOffset,hDef]
  have hOne := (abs_add_le (Q.coordinates (i+1)) (outputOffset Q.deficit i)).trans
    (add_le_add (hCoordinate _) hOut)
  have hTwo : |ClosingLayout.A g i * Q.input i| ≤ (M:ℤ)*W := by
    rw [abs_mul,abs_of_nonneg (by unfold ClosingLayout.A; positivity)]
    exact mul_le_mul (by unfold ClosingLayout.A; exact_mod_cast (hCoeffs i).1)
      (hInput i) (abs_nonneg _) (by positivity)
  exact (Q.parameter_bound i).trans (add_le_add (add_le_add hOne hTwo) (hOffset i))

end HarmoniousTrees.Compact.IntegralClosing
