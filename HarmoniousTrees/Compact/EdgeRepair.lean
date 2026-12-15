module

public import HarmoniousTrees.Compact.SimulatedChild

@[expose] public section

/-! Two children of zero repair a single prescribed edge request. -/

namespace HarmoniousTrees.Compact

def repairSite (A B : Finset ℤ) (Y z x : ℤ) :
    (insert Y A : Finset ℤ) ⊕ B → ℤ :=
  Sum.elim (fun a => x+a.val) (fun b => z-Y-x+b.val)

/-- In addition to the two chosen zero-child labels, their affine translates
for simulated returns and the label `Y+x` are all fresh. The fixed label
`Y` can be held in the protected set. -/
theorem exists_edge_repair_sites (S A B : Finset ℤ) {Y z : ℤ} :
    let n := (insert Y A).card + B.card
    ∃ x : ℤ, 0 < x ∧ x ≤ ((2*n*(n+S.card)+1 : ℕ) : ℤ) ∧
      Function.Injective (repairSite A B Y z x) ∧
      ∀ i, repairSite A B Y z x i ∉ S := by
  classical
  let Site := (insert Y A : Finset ℤ) ⊕ B
  let n := (insert Y A).card + B.card
  have hCard : Fintype.card Site = n := by simp [Site,n,Fintype.card_sum]
  let e : Site ≃ Fin n := (Fintype.equivFin Site).trans (finCongr hCard)
  let slope : Site → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)
  let offset : Site → ℤ := Sum.elim (fun a => a.val) (fun b => z-Y+b.val)
  have hSlope (i : Fin n) : slope (e.symm i) ≠ 0 := by
    cases h : e.symm i <;> simp [slope,h]
  have hDifferent : Function.Injective (fun i : Fin n => (slope (e.symm i),offset (e.symm i))) := by
    intro i j h
    apply e.symm.injective
    have hS := congrArg Prod.fst h
    have hO := congrArg Prod.snd h
    cases hi : e.symm i <;> cases hj : e.symm j
    · exact congrArg Sum.inl (Subtype.ext (by simpa [offset,hi,hj] using hO))
    · simp [slope,hi,hj] at hS
    · simp [slope,hi,hj] at hS
    · exact congrArg Sum.inr (Subtype.ext (by simpa [offset,hi,hj] using hO))
  obtain ⟨x,hx,hxCap,hInj,hFresh⟩ := exists_affine_list_avoiding
    (slope ∘ e.symm) (offset ∘ e.symm) hSlope hDifferent S
  have hValue (i : Site) : repairSite A B Y z x i = slope i*x+offset i := by
    cases i <;> simp [repairSite,slope,offset] <;> ring
  refine ⟨x,hx,hxCap,?_,?_⟩
  · intro i j hij
    apply e.injective
    apply hInj
    simpa only [Function.comp_apply,Equiv.symm_apply_apply,← hValue] using hij
  · intro i
    simpa only [Function.comp_apply,Equiv.symm_apply_apply,← hValue] using hFresh (e i)

theorem repair_children_balanced {Y z x : ℤ} {baseLabels baseColours : List ℤ}
    (hBase : baseColours.Perm baseLabels) :
    (baseColours ++ [x+Y,(z-Y-x)+(Y+x)]).Perm (baseLabels ++ [Y+x,z]) := by
  have h₁ : x+Y = Y+x := add_comm _ _
  have h₂ : (z-Y-x)+(Y+x) = z := by ring
  rw [h₁,h₂]
  exact hBase.append_right _

theorem repair_replaces_label {Y z x : ℤ} {baseLabels baseColours : List ℤ}
    (hBase : baseColours.Perm baseLabels) :
    (Y :: (baseColours ++ [x+Y,(z-Y-x)+(Y+x)])).Perm
      (z :: (baseLabels ++ [Y,Y+x])) := by
  apply ((repair_children_balanced hBase).cons Y).trans
  apply List.perm_iff_count.mpr
  intro a
  simp only [List.count_cons,List.count_append,List.count_nil]
  omega

end HarmoniousTrees.Compact
