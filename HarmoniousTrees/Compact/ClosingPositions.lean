module

public import HarmoniousTrees.Compact.ClosingLayout
public import HarmoniousTrees.Compact.AffineProgressions

@[expose] public section

/-! Choose three integral forest-chain parameters at mutually distinct sites. -/

namespace HarmoniousTrees.Compact.ClosingLayout

open HarmoniousTrees.RootedChains HarmoniousTrees.TwoRootedChains
open scoped BigOperators

def inputOffset (R : ℤ) : Fin 3 → ℤ := ![R,0,0]
def outputOffset (d : ℤ) : Fin 3 → ℤ := ![-d,0,0]

def A (g : Fin 3 → ClosingGroup) (i : Fin 3) : ℤ := (g i).terminal.coeff.1
def C (g : Fin 3 → ClosingGroup) (i : Fin 3) : ℤ := (g i).terminal.offset

abbrev Site (g : Fin 3 → ClosingGroup) (extra : Fin 3 → List ℤ) :=
  (Σ i : Fin 3, Fin (g i).rows.length) ⊕ (Σ i : Fin 3, Fin (extra i).length)

def candidate (g : Fin 3 → ClosingGroup) (R d : ℤ) (extra : Fin 3 → List ℤ) :
    Site g extra → AffineForm (Fin 3) ℤ :=
  Sum.elim (fun s => groupForm g (inputOffset R) (outputOffset d) s.1 ((g s.1).rows.get s.2))
    (fun s => axisForm g s.1 ((extra s.1).get s.2))

theorem candidate_injective (g : Fin 3 → ClosingGroup) (R d : ℤ) (extra : Fin 3 → List ℤ)
    (hExtra : ∀ i, (extra i).Nodup) (hInput : ∀ i, inputOffset R i ∉ extra i) :
    Function.Injective (candidate g R d extra) := by
  rintro (⟨i,u⟩|⟨i,u⟩) (⟨j,v⟩|⟨j,v⟩) he
  · by_cases hij : i = j
    · subst j
      have hv := groupForm_injective g _ _ i he
      have huv : u = v := Fin.ext ((g i).rows_nodup.getElem_inj_iff.mp hv)
      subst v
      rfl
    · exact (groupForm_ne_cross g _ _ hij (List.get_mem _ _) (List.get_mem _ _) he).elim
  · have hNe : (extra j).get v ≠ inputOffset R j :=
      fun e => hInput j (e ▸ List.get_mem _ v)
    exact (groupForm_ne_axis g _ _ (List.get_mem _ _) hNe he).elim
  · have hNe : (extra i).get u ≠ inputOffset R i :=
      fun e => hInput i (e ▸ List.get_mem _ u)
    exact (groupForm_ne_axis g _ _ (List.get_mem _ _) hNe he.symm).elim
  · have hCoeff := congrArg (fun f : AffineForm (Fin 3) ℤ => f.coeff i) he
    have hij : i = j := by
      by_contra h
      exact (scale_pos g).ne' (by simpa [candidate,axisForm,h] using hCoeff)
    subst j
    have hConstant := congrArg (fun f : AffineForm (Fin 3) ℤ => f.constant) he
    have hv : (extra i).get u = (extra i).get v :=
      mul_left_cancel₀ (scale_pos g).ne' hConstant
    have huv : u = v := Fin.ext ((hExtra i).getElem_inj_iff.mp hv)
    subst v
    rfl

theorem candidate_coeff_ne_zero (g : Fin 3 → ClosingGroup) (R d : ℤ) (extra : Fin 3 → List ℤ)
    (s : Site g extra) : (candidate g R d extra s).coeff ≠ fun _ => 0 := by
  cases s with
  | inl s => exact groupForm_coeff_ne_zero g _ _ (List.get_mem _ _)
  | inr s => exact axisForm_coeff_ne_zero g _ _

private theorem groupForm_eval (g : Fin 3 → ClosingGroup) (input output : Fin 3 → ℤ)
    (i : Fin 3) (row : RawRow) (values : Fin 3 → ℤ) :
    let n := solveGroup (g i).terminal row
    (groupForm g input output i row).eval values =
      factor g i * (n.1*(values i+input i)+n.2.1*(values (i+1)+output i)+n.2.2) := by
  fin_cases i <;>
    simp [groupForm,AffineForm.eval,Fin.sum_univ_three,branchForm,scaleCoefficients] <;> ring

private theorem axisForm_eval (g : Fin 3 → ClosingGroup) (i : Fin 3) (a : ℤ) (values : Fin 3 → ℤ) :
    (axisForm g i a).eval values = scale g * (values i+a) := by
  fin_cases i <;> simp [axisForm,AffineForm.eval,Fin.sum_univ_three] <;> ring

def siteValue (g : Fin 3 → ClosingGroup) (R : ℤ) (extra : Fin 3 → List ℤ)
    (values parameter : Fin 3 → ℤ) : Site g extra → ℤ :=
  Sum.elim (fun s => evalRaw (values s.1+inputOffset R s.1) (parameter s.1) ((g s.1).rows.get s.2))
    (fun s => values s.1+(extra s.1).get s.2)

theorem candidate_eval_of_terminal (g : Fin 3 → ClosingGroup) (R d : ℤ) (extra : Fin 3 → List ℤ)
    (values parameter : Fin 3 → ℤ)
    (hTerminal : ∀ i, evalRaw (values i+inputOffset R i) (parameter i) (g i).terminal =
      values (i+1)+outputOffset d i) (s : Site g extra) :
    (candidate g R d extra s).eval values = scale g * siteValue g R extra values parameter s := by
  rcases s with ⟨i,row⟩|⟨i,k⟩
  · simp only [candidate,siteValue,Sum.elim_inl]
    rw [groupForm_eval,← raw_numerator (g i).terminal _ _ _ _ (hTerminal i),
      ← mul_assoc,← B, factor_mul_B]
  · exact axisForm_eval g i _ values

def chosenCoordinates {g : Fin 3 → ClosingGroup} {R : ℤ}
    (res : ClosingResidues (A g) (B g) (C g) R) (a : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun i => res.base i+res.step*a i

def chosenParameters {g : Fin 3 → ClosingGroup} {R : ℤ}
    (res : ClosingResidues (A g) (B g) (C g) R) (a : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun i => (chosenCoordinates res a (i+1)+outputOffset res.deficit i -
    A g i*(chosenCoordinates res a i+inputOffset R i)-C g i) / B g i

theorem chosen_terminal {g : Fin 3 → ClosingGroup} {R : ℤ}
    (res : ClosingResidues (A g) (B g) (C g) R) (a : Fin 3 → ℤ) (i : Fin 3) :
    evalRaw (chosenCoordinates res a i+inputOffset R i) (chosenParameters res a i) (g i).terminal =
      chosenCoordinates res a (i+1)+outputOffset res.deficit i := by
  let values := chosenCoordinates res a
  let d := res.deficit
  have hDiv : B g i ∣ values (i+1)+outputOffset d i-A g i*(values i+inputOffset R i)-C g i := by
    obtain ⟨h₀,h₁,h₂⟩ := res.integer_parameters a
    fin_cases i
    · change B g 0 ∣ values 1 + -d - A g 0*(values 0+R)-C g 0
      simpa only [values,chosenCoordinates,d,sub_eq_add_neg] using h₀
    · change B g 1 ∣ values 2+0-A g 1*(values 1+0)-C g 1
      simpa only [values,chosenCoordinates,add_zero] using h₁
    · change B g 2 ∣ values 0+0-A g 2*(values 2+0)-C g 2
      simpa only [values,chosenCoordinates,add_zero] using h₂
  exact raw_terminal_value hDiv

/-- Select the cyclic input and output sites in their required residue
classes. The additional positions can include the earlier path and the
entire reserved interval apart from the second input. -/
theorem exists_closing_positions_with_residue (g : Fin 3 → ClosingGroup) (R : ℤ) (S : Finset ℤ)
    (extra : ℤ → Fin 3 → List ℤ) (hExtra : ∀ d i, (extra d i).Nodup)
    (hInput : ∀ d i, inputOffset R i ∉ extra d i)
    (res : ClosingResidues (A g) (B g) (C g) R) :
    let n := Fintype.card (Site g (extra res.deficit))
    ∃ (values parameter : Fin 3 → ℤ),
      (∀ i, evalRaw (values i+inputOffset R i) (parameter i) (g i).terminal =
        values (i+1)+outputOffset res.deficit i) ∧
      Function.Injective (siteValue g R (extra res.deficit) values parameter) ∧
      (∀ s, siteValue g R (extra res.deficit) values parameter s ∉ S) ∧
      ∀ i, |values i| ≤ |res.base i|+res.step*((2*n*(n+S.card)+1 : ℕ) : ℤ) := by
  classical
  let d := res.deficit
  let scaleSites := S.image (scale g * ·)
  obtain ⟨a,hBound,hInj,hFresh⟩ := exists_distinct_on_progressions res.base res.step_pos.ne'
    (candidate g R d (extra d)) (candidate_injective g R d _ (hExtra d) (hInput d))
    (candidate_coeff_ne_zero g R d _) scaleSites
  let values := chosenCoordinates res a
  let parameter := chosenParameters res a
  have hTerm (i : Fin 3) :
      evalRaw (values i+inputOffset R i) (parameter i) (g i).terminal =
        values (i+1)+outputOffset d i :=
    chosen_terminal res a i
  refine ⟨values,parameter,hTerm,?_,?_,?_⟩
  · intro u v he
    apply hInj
    change (candidate g R d (extra d) u).eval values = (candidate g R d (extra d) v).eval values
    rw [candidate_eval_of_terminal g R d _ values parameter hTerm,
      candidate_eval_of_terminal g R d _ values parameter hTerm,he]
  · intro u hu
    apply hFresh u
    change (candidate g R d (extra d) u).eval values ∈ scaleSites
    rw [candidate_eval_of_terminal g R d _ values parameter hTerm]
    exact Finset.mem_image_of_mem _ hu
  · intro i
    have h₁ : 0 ≤ a i := by have := (hBound i).1; omega
    have h₂ := abs_add_le (res.base i) (res.step*a i)
    rw [abs_mul,abs_of_pos res.step_pos,abs_of_nonneg h₁] at h₂
    have hCard : scaleSites.card ≤ S.card := Finset.card_image_le
    apply h₂.trans
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ res.step_pos.le
    exact (hBound i).2.trans (by exact_mod_cast (show 2*Fintype.card (Site g (extra d))*
      (Fintype.card (Site g (extra d))+scaleSites.card)+1 ≤
        2*Fintype.card (Site g (extra d))*(Fintype.card (Site g (extra d))+S.card)+1 by gcongr))

theorem exists_closing_positions (g : Fin 3 → ClosingGroup) (R : ℤ) (S : Finset ℤ)
    (extra : ℤ → Fin 3 → List ℤ) (hExtra : ∀ d i, (extra d i).Nodup)
    (hInput : ∀ d i, inputOffset R i ∉ extra d i) :
    ∃ (d : ℤ) (values parameter : Fin 3 → ℤ),
      (0 ≤ d ∧ d < B g 0) ∧
      (∀ i, evalRaw (values i+inputOffset R i) (parameter i) (g i).terminal =
        values (i+1)+outputOffset d i) ∧
      Function.Injective (siteValue g R (extra d) values parameter) ∧
      ∀ s, siteValue g R (extra d) values parameter s ∉ S := by
  obtain ⟨res⟩ := closing_residues (A g) (B g) (C g) R (B_pos g)
  obtain ⟨values,parameter,hTerm,hInj,hFresh,_⟩ :=
    exists_closing_positions_with_residue g R S extra hExtra hInput res
  exact ⟨res.deficit,values,parameter,⟨res.deficit_nonneg,res.deficit_lt⟩,hTerm,hInj,hFresh⟩

end HarmoniousTrees.Compact.ClosingLayout
