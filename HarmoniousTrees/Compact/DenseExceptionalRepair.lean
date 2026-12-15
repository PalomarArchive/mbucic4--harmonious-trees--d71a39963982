module

public import HarmoniousTrees.Compact.ExactPlacedBlocks
public import HarmoniousTrees.Compact.PathFinish

@[expose] public section

/-! The eight requests that place one exceptional path. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

open DenseExact Compact

noncomputable section

variable {n : ℕ} [NeZero n]

def exceptionalCoeff (j : Fin 8) : Fin 2 → ℤ :=
  ![![1,0],![0,1],![0,1],![-1,0],![1,1],![-1,0],![1,1],![-1,0]] j

def exceptionalOffset (γ e : ZMod n) (j : Fin 8) : ZMod n :=
  ![0,0,e,γ,-γ,γ+e,2-γ-e,γ+2 • e] j

def exceptionalPart (j : Fin 8) : Fin 3 := ![0,2,2,1,1,1,1,1] j

private theorem exceptional_forms_compatible (γ e : ZMod n)
    (hDouble : (2 : ℕ) • e ≠ 0) (hp : e ≠ 2) (hm : e ≠ -2)
    (shifts : Fin 3 → Fin 3 → Finset (ZMod n)) (hShift : ∀ i j, shifts i j ⊆ blockPartShifts n i j)
    (i j : Fin 8) (hne : i ≠ j) (hCoeff : exceptionalCoeff i = exceptionalCoeff j)
    (δ : ZMod n) (hδ : δ ∈ shifts (exceptionalPart i) (exceptionalPart j)) :
    exceptionalOffset γ e i-exceptionalOffset γ e j ≠ δ := by
  have he : e ≠ 0 := fun h => hDouble (by rw [h,smul_zero])
  have hz := hShift _ _ hδ
  fin_cases i <;> fin_cases j
  all_goals try exact (hne rfl).elim
  all_goals try
    have h0 := congrFun hCoeff (0 : Fin 2)
    simp [exceptionalCoeff] at h0
  all_goals try
    have h1 := congrFun hCoeff (1 : Fin 2)
    simp [exceptionalCoeff] at h1
  all_goals norm_num [exceptionalPart,blockPartShifts] at hz
  all_goals intro hEq
  case «1».«2» =>
    change 0-e=δ at hEq
    have hE : -e=δ := by linear_combination hEq
    rcases hz with h | h | h
    · exact he (by linear_combination -(hE.trans h))
    · exact hm (by linear_combination -(hE.trans h))
    · exact hp (by linear_combination -(hE.trans h))
  case «2».«1» =>
    change e-0=δ at hEq
    have hE : e=δ := by linear_combination hEq
    rcases hz with h | h | h
    · exact he (hE.trans h)
    · exact hp (hE.trans h)
    · exact hm (hE.trans h)
  case «3».«5» =>
    subst δ
    change γ-(γ+e)=0 at hEq
    exact he (by linear_combination -hEq)
  case «3».«7» =>
    subst δ
    change γ-(γ+2 • e)=0 at hEq
    exact hDouble (by linear_combination -hEq)
  case «4».«6» =>
    subst δ
    change -γ-(2-γ-e)=0 at hEq
    exact hp (by linear_combination hEq)
  case «5».«3» =>
    subst δ
    change γ+e-γ=0 at hEq
    exact he (by linear_combination hEq)
  case «5».«7» =>
    subst δ
    change γ+e-(γ+2 • e)=0 at hEq
    rw [two_nsmul] at hEq
    exact he (by linear_combination -hEq)
  case «6».«4» =>
    subst δ
    change 2-γ-e-(-γ)=0 at hEq
    exact hp (by linear_combination -hEq)
  case «7».«3» =>
    subst δ
    change γ+2 • e-γ=0 at hEq
    exact hDouble (by linear_combination hEq)
  case «7».«5» =>
    subst δ
    change γ+2 • e-(γ+e)=0 at hEq
    rw [two_nsmul] at hEq
    exact he (by linear_combination hEq)

private theorem exceptional_forms_nonempty (j : Fin 8) : (intFormSupport (exceptionalCoeff j)).Nonempty := by
  fin_cases j
  · exact ⟨0,by simp [mem_intFormSupport,exceptionalCoeff]⟩
  · exact ⟨1,by simp [mem_intFormSupport,exceptionalCoeff]⟩
  · exact ⟨1,by simp [mem_intFormSupport,exceptionalCoeff]⟩
  · exact ⟨0,by simp [mem_intFormSupport,exceptionalCoeff]⟩
  · exact ⟨0,by simp [mem_intFormSupport,exceptionalCoeff]⟩
  · exact ⟨0,by simp [mem_intFormSupport,exceptionalCoeff]⟩
  · exact ⟨0,by simp [mem_intFormSupport,exceptionalCoeff]⟩
  · exact ⟨0,by simp [mem_intFormSupport,exceptionalCoeff]⟩

theorem place_exceptional_path_from_catalogue (available : Triple (ZMod n)) (forbidden : Finset (ZMod n))
    (γ e : ZMod n) (hDouble : (2 : ℕ) • e ≠ 0) (hp : e ≠ 2) (hm : e ≠ -2)
    (shifts : Fin 3 → Fin 3 → Finset (ZMod n)) (hZero : ∀ i j, 0 ∈ shifts i j)
    (hShift : ∀ i j, shifts i j ⊆ blockPartShifts n i j)
    (hSupply : ∀ M : SignedMenu n, signedMenuCompatible M shifts →
      ∃ choices : Finset (ZMod n),
        10*forbidden.card+2*(requestConflicts (univ : Finset (Fin 8)) exceptionalPart shifts).card < choices.card ∧
        ∀ z ∈ choices, ∀ i ∈ signedMenuActive M, signedMenuValue M i z ∈ available (signedMenuPart M i)) :
    ∃ x t : ZMod n, x ∈ available 0 \ forbidden ∧
      t ∈ available 2 \ forbidden ∧ t+e ∈ available 2 \ forbidden ∧
      ∃ y : Fin 5 → ZMod n, Function.Injective y ∧ (∀ i, y i ∈ available 1 \ forbidden) ∧
        ∀ j : Fin 5, y j = exceptionalPathLabels x γ t e 2 j.succ.castSucc := by
  obtain ⟨a,hMem,hNo⟩ := repair_from_signed_catalogue available forbidden (univ : Finset (Fin 8))
    exceptionalCoeff (exceptionalOffset γ e) exceptionalPart shifts (fun j _ => exceptional_forms_nonempty j)
    (fun j _ i => by fin_cases j <;> fin_cases i <;> norm_num [exceptionalCoeff])
    (fun _ => (card_le_card (filter_subset _ _)).trans (by simp))
    (fun i _ j _ hne hc δ hd => exceptional_forms_compatible γ e hDouble hp hm shifts hShift i j hne hc δ hd)
    hSupply
  let x := a 0
  let t := a 1
  let g (j : Fin 8) := (intForm (exceptionalCoeff j) (exceptionalOffset γ e j)).eval a
  have hInjective : Function.Injective g := by
    intro i j he
    by_contra hne
    exact hNo i (mem_univ _) j (mem_univ _) hne 0 (hZero _ _) (sub_eq_zero.mpr he)
  have hValues (j : Fin 8) : g j =
      ![x,t,t+e,γ-x,t-(γ-x),γ-x+e,t+2-(γ-x)-e,γ-x+2 • e] j := by
    fin_cases j <;> simp [g,AffineForm.eval,intForm,exceptionalCoeff,exceptionalOffset,x,t,Fin.sum_univ_two] <;> abel
  let y (j : Fin 5) := g ⟨j.val+3,by have := j.isLt; omega⟩
  refine ⟨x,t,?_,?_,?_,y,?_ ,?_ ,?_⟩
  · have h := hMem 0 (mem_univ _)
    change g 0 ∈ _ ∧ g 0 ∉ _ at h
    rw [hValues] at h
    exact mem_sdiff.mpr h
  · have h := hMem 1 (mem_univ _)
    change g 1 ∈ _ ∧ g 1 ∉ _ at h
    rw [hValues] at h
    exact mem_sdiff.mpr h
  · have h := hMem 2 (mem_univ _)
    change g 2 ∈ _ ∧ g 2 ∉ _ at h
    rw [hValues] at h
    exact mem_sdiff.mpr h
  · intro j k he
    have h := congrArg Fin.val (hInjective he)
    apply Fin.ext
    change j.val+3=k.val+3 at h
    omega
  · intro i
    have h := hMem ⟨i.val+3,by have := i.isLt; omega⟩ (mem_univ _)
    fin_cases i <;> exact mem_sdiff.mpr h
  · intro j
    unfold y
    rw [hValues]
    fin_cases j <;> rfl

end

end HarmoniousTrees.CompactDense
