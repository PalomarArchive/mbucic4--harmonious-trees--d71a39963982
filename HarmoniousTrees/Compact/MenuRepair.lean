module

public import HarmoniousTrees.Compact.SignedMenuChoices
public import HarmoniousTrees.Compact.AffineRepair
public import HarmoniousTrees.Compact.LocalTrials

@[expose] public section

/-! Place multivariable affine requests using a one-variable signed menu catalogue. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

open Compact DenseExact

noncomputable section

variable {n : ℕ} [NeZero n] {X J : Type*} [Fintype X] [DecidableEq X] [DecidableEq J]

def intForm {X : Type*} (k : X → ℤ) (c : ZMod n) : AffineForm X (ZMod n) :=
  ⟨fun i => k i,c⟩

def intFormSupport (k : X → ℤ) : Finset X := univ.filter (fun x => k x ≠ 0)

theorem mem_intFormSupport (k : X → ℤ) (x : X) : x ∈ intFormSupport k ↔ k x ≠ 0 := by
  simp [intFormSupport]

theorem intForm_eval_local (k : X → ℤ) (c : ZMod n) (a b : X → ZMod n)
    (h : ∀ x ∈ intFormSupport k, a x = b x) : (intForm k c).eval a = (intForm k c).eval b := by
  unfold AffineForm.eval
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases hx : k x = 0
  · simp [intForm,hx]
  · rw [h x ((mem_intFormSupport k x).mpr hx)]

theorem intForm_eval_update (k : X → ℤ) (c : ZMod n) (a : X → ZMod n) (x : X) (z : ZMod n) :
    (intForm k c).eval (Function.update a x z) =
      (k x : ZMod n)*z + (intForm k c).eval (Function.update a x 0) := by
  rw [AffineForm.eval,AffineForm.eval,← sum_erase_add _ _ (mem_univ x),← sum_erase_add _ _ (mem_univ x)]
  simp only [Function.update_self,intForm,mul_zero,add_zero]
  have hSum : (∑ i ∈ univ.erase x, (k i : ZMod n)*Function.update a x z i) =
      ∑ i ∈ univ.erase x, (k i : ZMod n)*Function.update a x 0 i := by
    exact sum_congr rfl (fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1,
      Function.update_of_ne (mem_erase.mp hi).1])
  rw [hSum]
  abel

theorem intForm_eval_sub (k l : X → ℤ) (c d : ZMod n) (a : X → ZMod n) :
    (intForm (fun x => k x-l x) (c-d)).eval a = (intForm k c).eval a - (intForm l d).eval a := by
  simp only [AffineForm.eval,intForm,Int.cast_sub,sub_mul,sum_sub_distrib]
  abel

def requestConflicts (requests : Finset J) (part : J → Fin 3)
    (shifts : Fin 3 → Fin 3 → Finset (ZMod n)) : Finset (J × J × ZMod n) :=
  ((requests ×ˢ requests).filter (fun ij => ij.1 ≠ ij.2)).biUnion
    (fun ij => (shifts (part ij.1) (part ij.2)).image (fun δ => (ij.1,ij.2,δ)))

theorem mem_requestConflicts (requests : Finset J) (part : J → Fin 3)
    (shifts : Fin 3 → Fin 3 → Finset (ZMod n)) (i j : J) (δ : ZMod n) :
    (i,j,δ) ∈ requestConflicts requests part shifts ↔
      i ∈ requests ∧ j ∈ requests ∧ i ≠ j ∧ δ ∈ shifts (part i) (part j) := by
  simp only [requestConflicts,mem_biUnion,mem_filter,mem_product,mem_image,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨u,v⟩,⟨⟨hu,hv⟩,hne⟩,d,hd,hEq⟩
    rcases hEq with ⟨rfl,rfl,rfl⟩
    exact ⟨hu,hv,hne,hd⟩
  · rintro ⟨hi,hj,hne,hδ⟩
    exact ⟨(i,j),⟨⟨hi,hj⟩,hne⟩,δ,hδ,rfl,rfl,rfl⟩

theorem repair_from_signed_catalogue (available : Triple (ZMod n)) (forbidden : Finset (ZMod n))
    (requests : Finset J) (k : J → X → ℤ) (c : J → ZMod n) (part : J → Fin 3)
    (shifts : Fin 3 → Fin 3 → Finset (ZMod n))
    (hActive : ∀ j ∈ requests, (intFormSupport (k j)).Nonempty)
    (hSlope : ∀ j ∈ requests, ∀ x, |k j x| ≤ 1)
    (hFew : ∀ x, (requests.filter (fun j => k j x ≠ 0)).card ≤ 10)
    (hCompatible : ∀ i ∈ requests, ∀ j ∈ requests, i ≠ j → k i = k j →
      ∀ δ ∈ shifts (part i) (part j), c i-c j ≠ δ)
    (hSupply : ∀ M : SignedMenu n, signedMenuCompatible M shifts →
      ∃ choices : Finset (ZMod n), 10*forbidden.card+2*(requestConflicts requests part shifts).card < choices.card ∧
        ∀ z ∈ choices, ∀ i ∈ signedMenuActive M,
          signedMenuValue M i z ∈ available (signedMenuPart M i)) :
    ∃ assignment : X → ZMod n,
      (∀ j ∈ requests, (intForm (k j) (c j)).eval assignment ∈ available (part j) ∧
        (intForm (k j) (c j)).eval assignment ∉ forbidden) ∧
      ∀ i ∈ requests, ∀ j ∈ requests, i ≠ j → ∀ δ ∈ shifts (part i) (part j),
        (intForm (k i) (c i)).eval assignment-(intForm (k j) (c j)).eval assignment ≠ δ := by
  classical
  let P := requestConflicts requests part shifts
  let I := J ⊕ (J × J × ZMod n)
  let tests : Finset I := requests.image Sum.inl ∪ P.image Sum.inr
  let req (j : J) (a : X → ZMod n) := (intForm (k j) (c j)).eval a ∈ available (part j)
  let difference (e : J × J × ZMod n) (x : X) : ℤ := k e.1 x-k e.2.1 x
  let supp : I → Finset X
    | .inl j => intFormSupport (k j)
    | .inr e => intFormSupport (difference e)
  let bad : I → (X → ZMod n) → Prop
    | .inl j => fun a => (intForm (k j) (c j)).eval a ∈ forbidden
    | .inr e => fun a => (intForm (difference e) (c e.1-c e.2.1)).eval a = e.2.2
  let budget : I → X → ℕ
    | .inl _ => fun _ => forbidden.card
    | .inr _ => fun _ => 2
  have hTests (i : I) : i ∈ tests ↔ i.elim (fun j => j ∈ requests) (fun e => e ∈ P) := by
    cases i with
    | inl j =>
      constructor
      · intro h
        rcases mem_union.mp h with h | h
        · obtain ⟨v,hv,hEq⟩ := mem_image.mp h
          exact Sum.inl.inj hEq ▸ hv
        · obtain ⟨v,_,hEq⟩ := mem_image.mp h
          cases hEq
      · intro h
        exact mem_union_left _ (mem_image_of_mem _ h)
    | inr e =>
      constructor
      · intro h
        rcases mem_union.mp h with h | h
        · obtain ⟨v,_,hEq⟩ := mem_image.mp h
          cases hEq
        · obtain ⟨v,hv,hEq⟩ := mem_image.mp h
          exact Sum.inr.inj hEq ▸ hv
      · intro h
        exact mem_union_right _ (mem_image_of_mem _ h)
  have hUnary (j : J) (hj : j ∈ requests) (x : X) (hx : k j x ≠ 0) : k j x = 1 ∨ k j x = -1 := by
    have := abs_le.mp (hSlope j hj x)
    omega
  have hCost (x : X) : (∑ e ∈ tests.filter (fun e => x ∈ supp e), budget e x) ≤
      10*forbidden.card+2*P.card := by
    let A := requests.filter (fun j => k j x ≠ 0)
    have hFilter : tests.filter (fun e => x ∈ supp e) ⊆ A.image (Sum.inl : J → I) ∪ P.image Sum.inr := by
      intro e he
      obtain ⟨he,hs⟩ := mem_filter.mp he
      have h := (hTests e).mp he
      cases e with
      | inl j => exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨h,(mem_intFormSupport _ _).mp hs⟩))
      | inr e => exact mem_union_right _ (mem_image_of_mem _ h)
    refine (sum_le_sum_of_subset hFilter).trans ?_
    have hDisj : Disjoint (A.image (Sum.inl : J → I)) (P.image (Sum.inr : (J × J × ZMod n) → I)) := by
      refine disjoint_left.mpr (fun z hz hz' => ?_)
      obtain ⟨j,_,rfl⟩ := mem_image.mp hz
      obtain ⟨e,_,he⟩ := mem_image.mp hz'
      cases he
    rw [sum_union hDisj,sum_image Sum.inl_injective.injOn,sum_image Sum.inr_injective.injOn]
    change (∑ _j ∈ A, forbidden.card)+(∑ _e ∈ P, 2) ≤ _
    rw [sum_const,sum_const]
    change A.card*forbidden.card+P.card*2 ≤ 10*forbidden.card+2*P.card
    rw [mul_comm P.card]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (hFew x)) _
  have hBadEmpty (e : I) (he : e ∈ tests) (hEmpty : supp e = ∅) (a : X → ZMod n) : ¬bad e a := by
    have h := (hTests e).mp he
    cases e with
    | inl j => exact ((hActive j h).ne_empty hEmpty).elim
    | inr e =>
      obtain ⟨hi,hj,hne,hδ⟩ := (mem_requestConflicts requests part shifts _ _ _).mp h
      have hk : k e.1 = k e.2.1 := by
        funext x
        by_contra hDiff
        have hMem := (mem_intFormSupport (difference e) x).mpr (sub_ne_zero.mpr hDiff)
        rw [show intFormSupport (difference e) = ∅ from hEmpty] at hMem
        exact (notMem_empty _ hMem)
      simpa [bad,difference,hk,AffineForm.eval,intForm] using hCompatible _ hi _ hj hne hk _ hδ
  have hFibre (e : I) (he : e ∈ tests) (x : X) (hx : x ∈ supp e)
      (a : X → ZMod n) (choices : Finset (ZMod n)) :
      (choices.filter (fun z => bad e (Function.update a x z))).card ≤ budget e x := by
    have h := (hTests e).mp he
    cases e with
    | inl j =>
      have hk := (mem_intFormSupport _ _).mp hx
      let c₀ := (intForm (k j) (c j)).eval (Function.update a x 0)
      have hPre := int_affine_preimage_card_le (n := n) hk c₀ forbidden
      rw [show (k j x).natAbs = 1 by rcases hUnary j h x hk with hl | hl <;> rw [hl] <;> decide,mul_one] at hPre
      refine (card_le_card (t := univ.filter (fun z => (k j x : ZMod n)*z+c₀ ∈ forbidden)) ?_).trans hPre
      intro z hz
      have hz' := ((@Finset.mem_filter _ (fun z => bad (.inl j) (Function.update a x z))
        (fun _ => Classical.propDecidable _) choices z).mp hz).2
      change (intForm (k j) (c j)).eval (Function.update a x z) ∈ forbidden at hz'
      rw [intForm_eval_update] at hz'
      exact mem_filter.mpr ⟨mem_univ _,hz'⟩
    | inr e =>
      obtain ⟨hi,hj,_,_⟩ := (mem_requestConflicts requests part shifts _ _ _).mp h
      have hs₁ := abs_le.mp (hSlope e.1 hi x)
      have hs₂ := abs_le.mp (hSlope e.2.1 hj x)
      have hd : (difference e x).natAbs ≤ 2 := by dsimp only [difference]; omega
      have hf := affine_update_fibre_card_le (intForm (difference e) (c e.1-c e.2.1))
        a x choices e.2.2 ((mem_intFormSupport _ _).mp hx) rfl
      refine (card_le_card (t := choices.filter (fun z =>
        (intForm (difference e) (c e.1-c e.2.1)).eval (Function.update a x z)=e.2.2)) ?_).trans (hf.trans hd)
      intro z hz
      have hh := (@Finset.mem_filter _ (fun z => bad (.inr e) (Function.update a x z))
        (fun _ => Classical.propDecidable _) choices z).mp hz
      exact mem_filter.mpr ⟨hh.1,hh.2⟩
  have hEnough (chosen : Finset X) (x : X) (a : X → ZMod n) (hX : x ∉ chosen)
      (hAvoid : ∀ e ∈ tests, supp e ⊆ chosen → ¬bad e a) :
      ∃ choices : Finset (ZMod n),
        (∑ e ∈ tests.filter (fun e => x ∈ supp e), budget e x) < choices.card ∧
        ∀ z ∈ choices, ∀ j ∈ requests, x ∈ intFormSupport (k j) →
          intFormSupport (k j) ⊆ insert x chosen → req j (Function.update a x z) := by
    let ready := requests.filter (fun j => k j x ≠ 0 ∧ intFormSupport (k j) ⊆ insert x chosen)
    let offset (j : J) := (intForm (k j) (c j)).eval (Function.update a x 0)
    have hCount : ready.card ≤ 10 := (card_le_card (fun j hj => mem_filter.mpr
      ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.1⟩)).trans (hFew x)
    obtain ⟨M,iso,hMenu⟩ := signed_menu_represents ready hCount (fun j => k j x) offset part
      (fun j hj => hUnary j (mem_filter.mp hj).1 x (mem_filter.mp hj).2.1)
    have hGoodMenu : signedMenuCompatible M shifts := by
      rintro ⟨i,j,δ⟩ he hEqual
      obtain ⟨hi,hj,hne,hδ⟩ := (mem_signedMenuTests M shifts i j δ).mp he
      let u := iso.symm ⟨i,hi⟩
      let v := iso.symm ⟨j,hj⟩
      have hu := hMenu u
      have hv := hMenu v
      have hui : (iso u : Fin 10) = i := congrArg Subtype.val (iso.apply_symm_apply ⟨i,hi⟩)
      have hvj : (iso v : Fin 10) = j := congrArg Subtype.val (iso.apply_symm_apply ⟨j,hj⟩)
      rw [hui] at hu
      rw [hvj] at hv
      change signedMenuSlope M i = signedMenuSlope M j at hEqual
      have hK := hu.1.symm.trans (hEqual.trans hv.1)
      have huR := mem_filter.mp u.property
      have hvR := mem_filter.mp v.property
      have hNe : u.val ≠ v.val := fun h => hne (hui.symm.trans (congrArg (fun w : ready => (iso w : Fin 10)) (Subtype.ext h)) |>.trans hvj)
      let e : J × J × ZMod n := (u.val,v.val,δ)
      have hE : e ∈ P := (mem_requestConflicts requests part shifts _ _ _).mpr
        ⟨huR.1,hvR.1,hNe,by simpa only [signedMenuPart,hu.2.2,hv.2.2] using hδ⟩
      have hSupp : supp (.inr e) ⊆ chosen := by
        intro y hy
        have hDiff := (mem_intFormSupport (difference e) y).mp hy
        have hyx : y ≠ x := fun h => hDiff (by subst y; exact sub_eq_zero.mpr hK)
        have hy' : y ∈ insert x chosen := by
          by_cases hU : k u.val y = 0
          · exact hvR.2.2 ((mem_intFormSupport _ _).mpr (fun hV => hDiff (by simp [difference,e,hU,hV])))
          · exact huR.2.2 ((mem_intFormSupport _ _).mpr hU)
        exact (mem_insert.mp hy').resolve_left hyx
      have hTest : Sum.inr e ∈ tests := (hTests _).mpr hE
      have hSafe := hAvoid (.inr e) hTest hSupp
      intro hEq
      apply hSafe
      change (intForm (difference e) (c e.1-c e.2.1)).eval a = δ
      have hBefore := intForm_eval_local (difference e) (c e.1-c e.2.1)
        a (Function.update a x 0) (fun y hy => (Function.update_of_ne
          (fun h : y=x => hX (h ▸ hSupp hy)) _ _).symm)
      rw [hBefore,intForm_eval_sub]
      change offset u.val-offset v.val = δ
      rw [← hu.2.1,← hv.2.1]
      exact hEq
    obtain ⟨choices,hChoices,hAvailable⟩ := hSupply M hGoodMenu
    refine ⟨choices,(hCost x).trans_lt hChoices,?_⟩
    intro z hz j hj hx hs
    have hJ : j ∈ ready := mem_filter.mpr ⟨hj,(mem_intFormSupport _ _).mp hx,hs⟩
    have hj' := hMenu ⟨j,hJ⟩
    have hVal := hAvailable z hz (iso ⟨j,hJ⟩) (iso ⟨j,hJ⟩).property
    simp only [signedMenuValue,signedMenuPart,signedMenuOffset,hj'.1,hj'.2.1,hj'.2.2] at hVal
    change (intForm (k j) (c j)).eval (Function.update a x z) ∈ available (part j)
    rw [intForm_eval_update]
    exact hVal
  obtain ⟨a,hMembership,hAvoid⟩ := exists_repairing_local_requests requests tests
    (fun j => intFormSupport (k j)) supp req bad budget
    (fun j _ a b h => by dsimp only [req]; rw [intForm_eval_local _ _ _ _ h])
    (fun e _ a b h => by cases e <;> dsimp only [bad,supp] at * <;> rw [intForm_eval_local _ _ _ _ h])
    (fun j hj hs => ((hActive j hj).ne_empty hs).elim) hBadEmpty hFibre hEnough
  refine ⟨a,fun j hj => ⟨hMembership j hj,hAvoid (.inl j) ((hTests _).mpr hj)⟩,?_⟩
  intro i hi j hj hNe δ hδ
  have hE : (i,j,δ) ∈ P := (mem_requestConflicts requests part shifts _ _ _).mpr ⟨hi,hj,hNe,hδ⟩
  have hBad := hAvoid (.inr (i,j,δ)) ((hTests _).mpr hE)
  simpa only [bad,difference,intForm_eval_sub] using hBad

end

end HarmoniousTrees.CompactDense
