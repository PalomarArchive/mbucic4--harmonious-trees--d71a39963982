module

public import HarmoniousTrees.Compact.ClosingPositions
public import HarmoniousTrees.Compact.ClosingNegative

@[expose] public section

/-! Include the negative spine rows when choosing the actual integral
positions of a side-path closing triple. -/

namespace HarmoniousTrees.Compact.ClosingLayout

open HarmoniousTrees.RootedChains HarmoniousTrees.TwoRootedChains
open scoped BigOperators

abbrev SignedSite (g : Fin 3 → ClosingGroup) (extra negative : Fin 3 → List ℤ) :=
  Site g extra ⊕ (Σ i : Fin 3, Fin (negative i).length)

def signedCandidate (g : Fin 3 → ClosingGroup) (R d : ℤ) (extra negative : Fin 3 → List ℤ) :
    SignedSite g extra negative → AffineForm (Fin 3) ℤ :=
  Sum.elim (candidate g R d extra)
    (fun s => negativeForm g (inputOffset R) (outputOffset d) s.1 ((negative s.1).get s.2))

theorem signedCandidate_injective (g : Fin 3 → ClosingGroup) (R d : ℤ)
    (extra negative : Fin 3 → List ℤ)
    (hExtra : ∀ i, (extra i).Nodup) (hInput : ∀ i, inputOffset R i ∉ extra i)
    (hNeg : ∀ i, (negative i).Nodup) : Function.Injective (signedCandidate g R d extra negative) := by
  rintro (u|⟨i,u⟩) (v|⟨j,v⟩) he
  · exact congrArg Sum.inl (candidate_injective g R d extra hExtra hInput he)
  · cases u with
    | inl u =>
      exact (negativeForm_ne_group g _ _ j u.1 _ (List.get_mem _ _) he.symm).elim
    | inr u => exact (negativeForm_ne_axis g _ _ j u.1 _ _ he.symm).elim
  · cases v with
    | inl v =>
      exact (negativeForm_ne_group g _ _ i v.1 _ (List.get_mem _ _) he).elim
    | inr v => exact (negativeForm_ne_axis g _ _ i v.1 _ _ he).elim
  · by_cases hij : i = j
    · subst j
      have hRow := negativeForm_injective g _ _ i he
      have hIndex : u = v := Fin.ext ((hNeg i).getElem_inj_iff.mp hRow)
      subst v
      rfl
    · exact (negativeForm_ne_negative g _ _ hij _ _ he).elim

theorem signedCandidate_moves (g : Fin 3 → ClosingGroup) (R d : ℤ)
    (extra negative : Fin 3 → List ℤ) (s : SignedSite g extra negative) :
    (signedCandidate g R d extra negative s).coeff ≠ fun _ => 0 := by
  cases s with
  | inl s => exact candidate_coeff_ne_zero g R d extra s
  | inr s => exact negativeForm_coeff_ne_zero g _ _ _ _

def signedValue (g : Fin 3 → ClosingGroup) (R : ℤ) (extra negative : Fin 3 → List ℤ)
    (values parameter : Fin 3 → ℤ) : SignedSite g extra negative → ℤ :=
  Sum.elim (siteValue g R extra values parameter)
    (fun s => (negative s.1).get s.2-parameter s.1)

private theorem negativeForm_eval (g : Fin 3 → ClosingGroup) (input output : Fin 3 → ℤ)
    (i : Fin 3) (offset : ℤ) (values : Fin 3 → ℤ) :
    (negativeForm g input output i offset).eval values =
      factor g i * (A g i*(values i+input i) - (values (i+1)+output i) +
        B g i*offset + C g i) := by
  fin_cases i <;>
    simp [negativeForm,negativeCoefficients,AffineForm.eval,Fin.sum_univ_three,branchForm,A,C] <;> ring

theorem signedCandidate_eval_of_terminal (g : Fin 3 → ClosingGroup) (R d : ℤ)
    (extra negative : Fin 3 → List ℤ) (values parameter : Fin 3 → ℤ)
    (hTerminal : ∀ i, evalRaw (values i+inputOffset R i) (parameter i) (g i).terminal =
      values (i+1)+outputOffset d i) (s : SignedSite g extra negative) :
    (signedCandidate g R d extra negative s).eval values =
      scale g * signedValue g R extra negative values parameter s := by
  rcases s with s|⟨i,k⟩
  · exact candidate_eval_of_terminal g R d extra values parameter hTerminal s
  · simp only [signedCandidate,signedValue,Sum.elim_inr]
    rw [negativeForm_eval,← hTerminal i,← factor_mul_B g i]
    simp only [evalRaw,A,B,C]
    ring

/-- The closing assignments can use both positive-slope seed labels and
the negative-slope internal vertices of the side-path gadget. -/
theorem exists_signed_closing_positions (g : Fin 3 → ClosingGroup) (R : ℤ) (S : Finset ℤ)
    (extra : ℤ → Fin 3 → List ℤ) (negative : Fin 3 → List ℤ)
    (hExtra : ∀ d i, (extra d i).Nodup)
    (hInput : ∀ d i, inputOffset R i ∉ extra d i) (hNeg : ∀ i, (negative i).Nodup)
    (res : ClosingResidues (A g) (B g) (C g) R) :
    let n := Fintype.card (SignedSite g (extra res.deficit) negative)
    ∃ values parameter : Fin 3 → ℤ,
      (∀ i, evalRaw (values i+inputOffset R i) (parameter i) (g i).terminal =
        values (i+1)+outputOffset res.deficit i) ∧
      Function.Injective (signedValue g R (extra res.deficit) negative values parameter) ∧
      (∀ s, signedValue g R (extra res.deficit) negative values parameter s ∉ S) ∧
      ∀ i, |values i| ≤ |res.base i|+res.step*((2*n*(n+S.card)+1 : ℕ) : ℤ) := by
  classical
  let d := res.deficit
  let scaleSites := S.image (scale g * ·)
  obtain ⟨a,hBound,hInjective,hFresh⟩ := exists_distinct_on_progressions res.base res.step_pos.ne'
    (signedCandidate g R d (extra d) negative)
    (signedCandidate_injective g R d _ _ (hExtra d) (hInput d) hNeg)
    (signedCandidate_moves g R d _ _) scaleSites
  let coordinates := chosenCoordinates res a
  let parameters := chosenParameters res a
  have he (s : SignedSite g (extra d) negative) :
      (signedCandidate g R d (extra d) negative s).eval coordinates =
        scale g * signedValue g R (extra d) negative coordinates parameters s :=
    signedCandidate_eval_of_terminal g R d _ _ coordinates parameters (chosen_terminal res a) s
  refine ⟨coordinates,parameters,chosen_terminal res a,?_,?_,?_⟩
  · intro u v h
    apply hInjective
    change (signedCandidate g R d (extra d) negative u).eval coordinates =
      (signedCandidate g R d (extra d) negative v).eval coordinates
    rw [he,he,h]
  · intro s hs
    apply hFresh s
    change (signedCandidate g R d (extra d) negative s).eval coordinates ∈ scaleSites
    rw [he]
    exact Finset.mem_image_of_mem _ hs
  · intro i
    have h₁ : 0 ≤ a i := by have := (hBound i).1; omega
    have h₂ := abs_add_le (res.base i) (res.step*a i)
    rw [abs_mul,abs_of_pos res.step_pos,abs_of_nonneg h₁] at h₂
    have hCard : scaleSites.card ≤ S.card := Finset.card_image_le
    apply h₂.trans
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ res.step_pos.le
    exact (hBound i).2.trans (by exact_mod_cast (show 2*Fintype.card (SignedSite g (extra d) negative)*
      (Fintype.card (SignedSite g (extra d) negative)+scaleSites.card)+1 ≤
        2*Fintype.card (SignedSite g (extra d) negative)*
          (Fintype.card (SignedSite g (extra d) negative)+S.card)+1 by gcongr))

end HarmoniousTrees.Compact.ClosingLayout
