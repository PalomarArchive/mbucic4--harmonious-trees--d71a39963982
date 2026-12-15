module

public import HarmoniousTrees.Compact.ClosingResidues

@[expose] public section

/-! Distinct affine forms for the three cyclic closing groups and the
positions of the ordinary path and reserved interval. -/

namespace HarmoniousTrees.Compact

open RootedChains TwoRootedChains

namespace ClosingLayout

def B (g : Fin 3 → ClosingGroup) (i : Fin 3) : ℤ := (g i).terminal.coeff.2

def scale (g : Fin 3 → ClosingGroup) : ℤ := B g 0 * B g 1 * B g 2

def factor (g : Fin 3 → ClosingGroup) (i : Fin 3) : ℤ :=
  B g (i+1) * B g (i+2)

theorem B_pos (g : Fin 3 → ClosingGroup) (i : Fin 3) : 0 < B g i := by
  change (0:ℤ) < ((g i).terminal.coeff.2 : ℤ)
  exact_mod_cast (g i).B_pos

theorem factor_pos (g : Fin 3 → ClosingGroup) (i : Fin 3) : 0 < factor g i :=
  mul_pos (B_pos _ _) (B_pos _ _)

theorem scale_pos (g : Fin 3 → ClosingGroup) : 0 < scale g :=
  mul_pos (mul_pos (B_pos _ _) (B_pos _ _)) (B_pos _ _)

theorem factor_mul_B (g : Fin 3 → ClosingGroup) (i : Fin 3) : factor g i * B g i = scale g := by
  fin_cases i
  · change B g 1 * B g 2 * B g 0 = B g 0 * B g 1 * B g 2
    ring
  · change B g 2 * B g 0 * B g 1 = B g 0 * B g 1 * B g 2
    ring
  · rfl

def groupForm (g : Fin 3 → ClosingGroup) (input output : Fin 3 → ℤ) (i : Fin 3) (row : RawRow) :
    AffineForm (Fin 3) ℤ :=
  let num := solveGroup (g i).terminal row
  let fac := factor g i
  ⟨branchForm i (i+1) (scaleCoefficients fac (num.1,num.2.1)),
    fac * (num.1*input i + num.2.1*output i + num.2.2)⟩

def axisForm (g : Fin 3 → ClosingGroup) (i : Fin 3) (a : ℤ) : AffineForm (Fin 3) ℤ :=
  ⟨fun j => if j = i then scale g else 0,scale g*a⟩

private theorem next_ne (i : Fin 3) : i+1 ≠ i := by fin_cases i <;> decide

private theorem next_injective : Function.Injective (fun i : Fin 3 => i+1) :=
  fun _ _ he => add_right_cancel he

private theorem next_not_mutual (i j : Fin 3) : ¬(i = j+1 ∧ i+1 = j) := by
  fin_cases i <;> fin_cases j <;> decide

theorem group_shape (g : Fin 3 → ClosingGroup) {i : Fin 3} {row : RawRow}
    (h : row ∈ (g i).rows) :
    EndpointShape (scale g) (scaleCoefficients (factor g i) (solved (g i).terminal.coeff row.coeff)) := by
  rw [← factor_mul_B g i]
  exact RootedChains.endpoint_shape_scale (factor_pos g i) ((g i).row_endpoints h)

theorem groupForm_injective (g : Fin 3 → ClosingGroup) (input output : Fin 3 → ℤ) (i : Fin 3) :
    Function.Injective (groupForm g input output i) := by
  intro u v he
  have hfac := (factor_pos g i).ne'
  have h₁ := congrArg (fun f : AffineForm (Fin 3) ℤ => f.coeff i) he
  have h₂ := congrArg (fun f : AffineForm (Fin 3) ℤ => f.coeff (i+1)) he
  have h₀ := congrArg (fun f : AffineForm (Fin 3) ℤ => f.constant) he
  have hh₁ : factor g i * (solveGroup (g i).terminal u).1 =
      factor g i * (solveGroup (g i).terminal v).1 := by simpa [groupForm,branchForm,scaleCoefficients] using h₁
  have hh₂ : factor g i * (solveGroup (g i).terminal u).2.1 =
      factor g i * (solveGroup (g i).terminal v).2.1 := by
    simpa [groupForm,branchForm,scaleCoefficients,next_ne i] using h₂
  simp only [groupForm] at h₀
  have h₁' := mul_left_cancel₀ hfac hh₁
  have h₂' := mul_left_cancel₀ hfac hh₂
  have h₀' := mul_left_cancel₀ hfac h₀
  rw [h₁',h₂'] at h₀'
  exact solve_group_injective (g i).B_pos (Prod.ext h₁' (Prod.ext h₂' (add_left_cancel h₀')))

theorem groupForm_ne_cross (g : Fin 3 → ClosingGroup) (input output : Fin 3 → ℤ)
    {i j : Fin 3} {u v : RawRow} (hij : i ≠ j) (hu : u ∈ (g i).rows) (hv : v ∈ (g j).rows) :
    groupForm g input output i u ≠ groupForm g input output j v := by
  intro h
  exact crossing_branch_forms_ne (scale_pos g) (group_shape g hu) (group_shape g hv)
    (next_ne i).symm (next_ne j).symm hij (fun he => hij (next_injective he))
    (next_not_mutual i j) (congrArg AffineForm.coeff h)

theorem groupForm_coeff_ne_zero (g : Fin 3 → ClosingGroup) (input output : Fin 3 → ℤ)
    {i : Fin 3} {row : RawRow} (hr : row ∈ (g i).rows) :
    (groupForm g input output i row).coeff ≠ fun _ => 0 := by
  intro h
  have h₁ := congrFun h i
  have h₂ := congrFun h (i+1)
  have hh₁ : (scaleCoefficients (factor g i) (solved (g i).terminal.coeff row.coeff)).1 = 0 := by
    simpa [groupForm,branchForm,solveGroup] using h₁
  have hh₂ : (scaleCoefficients (factor g i) (solved (g i).terminal.coeff row.coeff)).2 = 0 := by
    simpa [groupForm,branchForm,solveGroup,next_ne i] using h₂
  have hp := (group_shape g hr).1 hh₂
  exact (scale_pos g).ne' (hp.symm.trans hh₁)

theorem axisForm_coeff_ne_zero (g : Fin 3 → ClosingGroup) (i : Fin 3) (a : ℤ) :
    (axisForm g i a).coeff ≠ fun _ => 0 := by
  intro h
  exact (scale_pos g).ne' (by simpa [axisForm] using congrFun h i)

theorem groupForm_ne_axis (g : Fin 3 → ClosingGroup) (input output : Fin 3 → ℤ)
    {i j : Fin 3} {row : RawRow} {a : ℤ} (hr : row ∈ (g i).rows)
    (hInput : a ≠ input j) :
    groupForm g input output i row ≠ axisForm g j a := by
  intro h
  have hx := congrArg (fun f : AffineForm (Fin 3) ℤ => f.coeff i) h
  have hy := congrArg (fun f : AffineForm (Fin 3) ℤ => f.coeff (i+1)) h
  have hFac := (factor_pos g i).ne'
  by_cases hi : i = j
  · subst j
    have hβ : row.coeff.2 = 0 := by
      simpa [groupForm,branchForm,scaleCoefficients,next_ne i,axisForm,solveGroup,solved,hFac] using hy
    have hRow := (g i).row_zero_second hr hβ
    subst row
    have hh := congrArg (fun f : AffineForm (Fin 3) ℤ => f.constant) h
    simp only [groupForm,axisForm,solveGroup,solved,rawStart,start,Nat.cast_one,
      Nat.cast_zero,mul_one,mul_zero,zero_mul,sub_zero,add_zero] at hh
    change factor g i * (B g i * input i) = scale g*a at hh
    rw [← mul_assoc,factor_mul_B] at hh
    exact hInput (mul_left_cancel₀ (scale_pos g).ne' hh.symm)
  · have hx' : (scaleCoefficients (factor g i) (solved (g i).terminal.coeff row.coeff)).1 = 0 := by
      simpa [groupForm,axisForm,branchForm,solveGroup,hi] using hx
    have hEnd := ((group_shape g hr).2 hx').2
    by_cases hj : i+1 = j
    · have hy' : (scaleCoefficients (factor g i) (solved (g i).terminal.coeff row.coeff)).2 =
          scale g := by
        have hj' : j ≠ i := fun h => hi h.symm
        simpa [groupForm,axisForm,branchForm,solveGroup,next_ne i,hj,hj'] using hy
      exact (ne_of_lt hEnd) hy'
    · have hy' : (scaleCoefficients (factor g i) (solved (g i).terminal.coeff row.coeff)).2 = 0 := by
        simpa [groupForm,axisForm,branchForm,solveGroup,next_ne i,hj] using hy
      exact ((group_shape g hr).2 hx').1.ne' hy'

end ClosingLayout

end HarmoniousTrees.Compact
