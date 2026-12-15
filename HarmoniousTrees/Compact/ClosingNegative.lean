module

public import HarmoniousTrees.Compact.ClosingLayout

@[expose] public section

/-! The negative-slope spine rows used by a side-path closing assignment. -/

namespace HarmoniousTrees.Compact.ClosingLayout

open HarmoniousTrees.RootedChains HarmoniousTrees.TwoRootedChains

def negativeCoefficients (g : Fin 3 → ClosingGroup) (i : Fin 3) : ℤ × ℤ :=
  (factor g i * (g i).terminal.coeff.1,-factor g i)

def negativeForm (g : Fin 3 → ClosingGroup) (input output : Fin 3 → ℤ) (i : Fin 3) (offset : ℤ) :
    AffineForm (Fin 3) ℤ :=
  let c := negativeCoefficients g i
  ⟨branchForm i (i+1) c,
    c.1*input i + c.2*output i + factor g i*(B g i * offset + (g i).terminal.offset)⟩

private theorem next_ne (i : Fin 3) : i+1 ≠ i := by fin_cases i <;> decide

private theorem next_not_mutual (i j : Fin 3) : ¬(i = j+1 ∧ i+1 = j) := by
  fin_cases i <;> fin_cases j <;> decide

theorem negative_coefficients_bounds (g : Fin 3 → ClosingGroup) (i : Fin 3) :
    0 < (negativeCoefficients g i).1 ∧ (negativeCoefficients g i).2 < 0 := by
  have h : 0 < ((g i).terminal.coeff.1 : ℤ) := by exact_mod_cast (g i).A_pos
  exact ⟨mul_pos (factor_pos g i) h,neg_neg_of_pos (factor_pos g i)⟩

theorem negative_shape (g : Fin 3 → ClosingGroup) (i : Fin 3) :
    EndpointShape (scale g) (negativeCoefficients g i) :=
  ⟨fun h => ((negative_coefficients_bounds g i).2.ne h).elim,
    fun h => ((negative_coefficients_bounds g i).1.ne' h).elim⟩

theorem negativeForm_injective (g : Fin 3 → ClosingGroup) (input output : Fin 3 → ℤ)
    (i : Fin 3) : Function.Injective (negativeForm g input output i) := by
  intro a b h
  have eq := congrArg AffineForm.constant h
  simp only [negativeForm] at eq
  exact mul_left_cancel₀ (B_pos g i).ne' (add_right_cancel
    (mul_left_cancel₀ (factor_pos g i).ne' (add_left_cancel eq)))

theorem negativeForm_ne_negative (g : Fin 3 → ClosingGroup) (input output : Fin 3 → ℤ)
    {i j : Fin 3} (h : i ≠ j) (a b : ℤ) :
    negativeForm g input output i a ≠ negativeForm g input output j b := by
  intro he
  exact crossing_branch_forms_ne (scale_pos g) (negative_shape g i) (negative_shape g j)
    (next_ne i).symm (next_ne j).symm h (fun e => h (add_right_cancel e))
    (next_not_mutual i j) (congrArg AffineForm.coeff he)

theorem negativeForm_ne_group (g : Fin 3 → ClosingGroup) (input output : Fin 3 → ℤ)
    (i j : Fin 3) (a : ℤ) {r : RawRow} (hRow : r ∈ (g j).rows) :
    negativeForm g input output i a ≠ groupForm g input output j r := by
  intro h
  by_cases hij : i = j
  · subst j
    have eq := congrArg (fun f : AffineForm (Fin 3) ℤ => f.coeff (i+1)) h
    have eq' : (negativeCoefficients g i).2 = factor g i*r.coeff.2 := by
      simpa [negativeForm,groupForm,branchForm,next_ne i,scaleCoefficients,solveGroup,solved] using eq
    have hNonneg : 0 ≤ factor g i*(r.coeff.2 : ℤ) :=
      mul_nonneg (factor_pos g i).le (by positivity)
    exact (not_lt_of_ge (eq' ▸ hNonneg)) (negative_coefficients_bounds g i).2
  · exact crossing_branch_forms_ne (scale_pos g) (negative_shape g i) (group_shape g hRow)
      (next_ne i).symm (next_ne j).symm hij (fun e => hij (add_right_cancel e))
      (next_not_mutual i j) (congrArg AffineForm.coeff h)

theorem negativeForm_ne_axis (g : Fin 3 → ClosingGroup) (input output : Fin 3 → ℤ)
    (i j : Fin 3) (a b : ℤ) : negativeForm g input output i a ≠ axisForm g j b := by
  intro h
  by_cases hij : i = j
  · subst j
    have he := congrArg (fun f : AffineForm (Fin 3) ℤ => f.coeff (i+1)) h
    exact (negative_coefficients_bounds g i).2.ne
      (by simpa [negativeForm,branchForm,axisForm,next_ne i] using he)
  · have he := congrArg (fun f : AffineForm (Fin 3) ℤ => f.coeff i) h
    exact (negative_coefficients_bounds g i).1.ne'
      (by simpa [negativeForm,branchForm,axisForm,hij] using he)

theorem negativeForm_coeff_ne_zero (g : Fin 3 → ClosingGroup) (input output : Fin 3 → ℤ)
    (i : Fin 3) (offset : ℤ) : (negativeForm g input output i offset).coeff ≠ fun _ => 0 := by
  intro h
  exact (negative_coefficients_bounds g i).1.ne'
    (by simpa [negativeForm,branchForm] using congrFun h i)

end HarmoniousTrees.Compact.ClosingLayout
