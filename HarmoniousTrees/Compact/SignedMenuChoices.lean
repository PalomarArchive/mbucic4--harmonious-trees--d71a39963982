module

public import HarmoniousTrees.Compact.SignedMenus
public import HarmoniousTrees.Compact.CatalogueValidity

@[expose] public section

/-! Every compatible signed menu has all but a bounded number of cyclic trials. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {n : ℕ} [NeZero n]

def signedMenuPart (M : SignedMenu n) (j : Fin 10) : Fin 3 := (signedMenuData M j).2.2

def signedMenuOffset (M : SignedMenu n) (j : Fin 10) : ZMod n := (signedMenuData M j).2.1

def signedMenuValue (M : SignedMenu n) (j : Fin 10) (x : ZMod n) : ZMod n :=
  (signedMenuSlope M j : ZMod n)*x + signedMenuOffset M j

def signedMenuTests (M : SignedMenu n) (shifts : Fin 3 → Fin 3 → Finset (ZMod n)) :
    Finset (Fin 10 × Fin 10 × ZMod n) :=
  (((signedMenuActive M) ×ˢ (signedMenuActive M)).filter (fun ij => ij.1 ≠ ij.2)).biUnion
    (fun ij => (shifts (signedMenuPart M ij.1) (signedMenuPart M ij.2)).image (fun a => (ij.1,ij.2,a)))

theorem mem_signedMenuTests (M : SignedMenu n) (shifts : Fin 3 → Fin 3 → Finset (ZMod n))
    (i j : Fin 10) (δ : ZMod n) :
    (i,j,δ) ∈ signedMenuTests M shifts ↔
      i ∈ signedMenuActive M ∧ j ∈ signedMenuActive M ∧ i ≠ j ∧
        δ ∈ shifts (signedMenuPart M i) (signedMenuPart M j) := by
  simp only [signedMenuTests,mem_biUnion,mem_filter,mem_product,mem_image,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨u,v⟩,⟨⟨hu,hv⟩,hne⟩,a,ha,hEq⟩
    rcases hEq with ⟨rfl,rfl,rfl⟩
    exact ⟨hu,hv,hne,ha⟩
  · rintro ⟨hi,hj,hne,hδ⟩
    exact ⟨(i,j),⟨⟨hi,hj⟩,hne⟩,δ,hδ,rfl,rfl,rfl⟩

def signedMenuCompatible (M : SignedMenu n) (shifts : Fin 3 → Fin 3 → Finset (ZMod n)) : Prop :=
  ∀ e ∈ signedMenuTests M shifts, signedMenuSlope M e.1 = signedMenuSlope M e.2.1 →
    signedMenuOffset M e.1 - signedMenuOffset M e.2.1 ≠ e.2.2

def signedMenuTrials (M : SignedMenu n) (shifts : Fin 3 → Fin 3 → Finset (ZMod n)) :
    Finset (ZMod n) :=
  affineComparisonChoices (signedMenuTests M shifts) (signedMenuSlope M) (signedMenuOffset M)

theorem signed_menu_trial_no_conflict (M : SignedMenu n) (shifts : Fin 3 → Fin 3 → Finset (ZMod n))
    {i j : Fin 10} (hi : i ∈ signedMenuActive M) (hj : j ∈ signedMenuActive M) (hne : i ≠ j)
    {δ : ZMod n} (hδ : δ ∈ shifts (signedMenuPart M i) (signedMenuPart M j))
    {x : ZMod n} (hx : x ∈ signedMenuTrials M shifts) :
    signedMenuValue M i x - signedMenuValue M j x ≠ δ := by
  simp only [signedMenuTrials,affineComparisonChoices,mem_filter,mem_univ,true_and] at hx
  exact hx _ ((mem_signedMenuTests M shifts i j δ).mpr ⟨hi,hj,hne,hδ⟩)

theorem signed_menu_trial_injective (M : SignedMenu n) (shifts : Fin 3 → Fin 3 → Finset (ZMod n))
    (hZero : ∀ i j, 0 ∈ shifts i j) {x : ZMod n} (hx : x ∈ signedMenuTrials M shifts) :
    Set.InjOn (fun i => signedMenuValue M i x) (signedMenuActive M : Set (Fin 10)) := by
  intro i hi j hj hEq
  by_contra hne
  exact signed_menu_trial_no_conflict M shifts hi hj hne (hZero _ _) hx (sub_eq_zero.mpr hEq)

theorem signed_menu_tests_card (M : SignedMenu n) (shifts : Fin 3 → Fin 3 → Finset (ZMod n))
    (B : ℕ) (hShift : ∀ i j, (shifts i j).card ≤ B) : (signedMenuTests M shifts).card ≤ 100*B := by
  have hActive : (signedMenuActive M).card ≤ 10 := by
    exact (card_le_card (subset_univ _)).trans_eq (by simp)
  let P := ((signedMenuActive M) ×ˢ (signedMenuActive M)).filter (fun ij => ij.1 ≠ ij.2)
  have hP : P.card ≤ 100 := by
    exact (card_le_card (filter_subset _ _)).trans ((card_product ..).trans_le
      ((Nat.mul_le_mul hActive hActive).trans_eq (by decide)))
  apply card_biUnion_le.trans
  refine (sum_le_sum (fun ij (_ : ij ∈ P) => card_image_le.trans (hShift _ _))).trans ?_
  rw [sum_const]
  change P.card*B ≤ 100*B
  exact Nat.mul_le_mul_right B hP

theorem signed_menu_trials_card (M : SignedMenu n) (shifts : Fin 3 → Fin 3 → Finset (ZMod n))
    (B : ℕ) (hShift : ∀ i j, (shifts i j).card ≤ B) (hCompatible : signedMenuCompatible M shifts) :
    n-200*B ≤ (signedMenuTrials M shifts).card := by
  have hSlope (e : Fin 10 × Fin 10 × ZMod n) :
      (signedMenuSlope M e.1-signedMenuSlope M e.2.1).natAbs ≤ 2 := by
    unfold signedMenuSlope
    split <;> split <;> decide
  have hCount := affine_comparison_choices_card (signedMenuTests M shifts)
    (signedMenuSlope M) (signedMenuOffset M) 2 (fun e _ => hSlope e) hCompatible
  have hBad : (signedMenuTests M shifts).card*2 ≤ 200*B := by
    calc
      _ ≤ (100*B)*2 := Nat.mul_le_mul_right 2 (signed_menu_tests_card M shifts B hShift)
      _ = _ := by ring
  exact (Nat.sub_le_sub_left hBad n).trans hCount

end

end HarmoniousTrees.CompactDense
