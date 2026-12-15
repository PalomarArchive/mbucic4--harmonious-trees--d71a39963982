module

public import HarmoniousTrees.Compact.ExactAuxiliarySets
public import HarmoniousTrees.Compact.MenuRepair
public import HarmoniousTrees.Compact.ExactPerturbation

@[expose] public section

/-! Build a fresh auxiliary set of any prescribed unit-coordinate charge. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

open Compact DenseExact HallPaige

noncomputable section

variable {n : ℕ} [NeZero n]

abbrev AuxFree (a b : ℕ) := Fin a ⊕ Fin b ⊕ Unit

abbrev AuxRequest (a b : ℕ) := AuxFree a b ⊕ Unit

def auxPart {a b : ℕ} : AuxRequest a b → Fin 3
  | .inl (.inl _) => 0
  | .inl (.inr (.inl _)) => 1
  | .inl (.inr (.inr _)) => 2
  | .inr _ => 2

def auxCoinCoeff {a b : ℕ} : AuxRequest a b → AuxFree a b → ℤ
  | .inl x, y => if x=y then 1 else 0
  | .inr _, .inr (.inr _) => -1
  | .inr _, _ => 1

def auxOffset {a b : ℕ} (z : ZMod n) : AuxRequest a b → ZMod n
  | .inl _ => 0
  | .inr _ => -z

private theorem auxCoeff_inj {a b : ℕ} : Function.Injective (@auxCoinCoeff a b) := by
  intro i j h
  rcases i with x | ⟨⟩ <;> rcases j with y | ⟨⟩
  · by_cases hxy : x=y
    · exact congrArg Sum.inl hxy
    · have he := congrFun h x
      simp [auxCoinCoeff,Ne.symm hxy] at he
  · have he := congrFun h (.inr (.inr ()))
    change (if x=.inr (.inr ()) then (1 : ℤ) else 0) = -1 at he
    split_ifs at he <;> norm_num at he
  · have he := congrFun h (.inr (.inr ()))
    change (-1 : ℤ) = (if y=.inr (.inr ()) then 1 else 0) at he
    split_ifs at he <;> norm_num at he
  · rfl

private theorem auxForm_free {a b : ℕ} (z : ZMod n) (f : AuxFree a b → ZMod n) (x : AuxFree a b) :
    (intForm (auxCoinCoeff (.inl x)) (auxOffset z (.inl x))).eval f = f x := by
  simp only [AffineForm.eval,intForm,auxCoinCoeff,auxOffset,zero_add]
  have h (y : AuxFree a b) : (↑(if x=y then (1 : ℤ) else 0) : ZMod n)*f y = if y=x then f y else 0 := by
    by_cases he : y=x
    · subst y
      simp
    · simp [he,Ne.symm he]
  simp_rw [h]
  simp

private theorem auxForm_last {a b : ℕ} (z : ZMod n) (f : AuxFree a b → ZMod n) :
    (intForm (auxCoinCoeff (.inr ())) (auxOffset (a := a) (b := b) z (.inr ()))).eval f =
      -auxiliaryLast z (fun i => f (.inl i)) (fun j => f (.inr (.inl j))) (-f (.inr (.inr ()))) := by
  simp [AffineForm.eval,intForm,auxOffset,Fintype.sum_sum_type,auxCoinCoeff,auxiliaryLast] <;> abel

theorem exists_auxiliary_charge_from_signed_catalogue (available : Triple (ZMod n))
    (forbidden : Finset (ZMod n)) (shifts : Fin 3 → Fin 3 → Finset (ZMod n))
    (hZero : ∀ i j, 0 ∈ shifts i j)
    (z : ZMod n) (u v : ℤ) (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hSupply : ∀ M : SignedMenu n, signedMenuCompatible M shifts →
      ∃ choices : Finset (ZMod n),
        10*forbidden.card+2*(requestConflicts
          (univ : Finset (AuxRequest (2+u).toNat (2+v).toNat)) auxPart shifts).card < choices.card ∧
        ∀ z ∈ choices, ∀ i ∈ signedMenuActive M, signedMenuValue M i z ∈ available (signedMenuPart M i)) :
    ∃ P : Triple (ZMod n), blockCharge (flipThird P) = (z,u,v) ∧
      (∀ i, P i ⊆ available i \ forbidden) ∧ tripleSize P ≤ 8 := by
  let a := (2+u).toNat
  let b := (2+v).toNat
  have hU := abs_le.mp hu
  have hV := abs_le.mp hv
  have hSize : a+b+2 ≤ 8 := by dsimp only [a,b]; omega
  have hCoeff (i : AuxRequest a b) : (intFormSupport (auxCoinCoeff i)).Nonempty := by
    cases i with
    | inl x => exact ⟨x,by simp [mem_intFormSupport,auxCoinCoeff]⟩
    | inr _ => exact ⟨.inr (.inr ()),by simp [mem_intFormSupport,auxCoinCoeff]⟩
  have hSmall (i : AuxRequest a b) (x : AuxFree a b) : |auxCoinCoeff i x| ≤ 1 := by
    rcases i with y | s
    · change |(if y=x then (1 : ℤ) else 0)| ≤ 1
      split_ifs <;> decide
    · rcases x with p | q
      · change |(1 : ℤ)| ≤ 1
        decide
      · cases q
        · change |(1 : ℤ)| ≤ 1
          decide
        · change |(-1 : ℤ)| ≤ 1
          decide
  have hFew (x : AuxFree a b) : ((univ : Finset (AuxRequest a b)).filter
      (fun i => auxCoinCoeff i x ≠ 0)).card ≤ 10 := by
    refine (card_le_card (filter_subset _ _)).trans ?_
    rw [card_univ,Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_unit]
    omega
  obtain ⟨f,hMem,hSeparate⟩ := repair_from_signed_catalogue available forbidden (univ : Finset (AuxRequest a b))
    auxCoinCoeff (auxOffset z) auxPart shifts (fun i _ => hCoeff i) (fun i _ x => hSmall i x) hFew
    (fun i _ j _ hne he _ _ => (hne (auxCoeff_inj he)).elim) hSupply
  let g (i : AuxRequest a b) := (intForm (auxCoinCoeff i) (auxOffset z i)).eval f
  have hg : Function.Injective g := by
    intro i j h
    by_contra he
    exact hSeparate i (mem_univ _) j (mem_univ _) he 0 (hZero _ _) (sub_eq_zero.mpr h)
  let first (i : Fin a) := f (.inl i)
  let second (j : Fin b) := f (.inr (.inl j))
  let t := -f (.inr (.inr ()))
  let raw := auxiliaryPieces z first second t
  have hFirst : Function.Injective first := by
    intro i j h
    have hEq : g (.inl (.inl i)) = g (.inl (.inl j)) := by simpa only [g,auxForm_free] using h
    exact Sum.inl.inj (Sum.inl.inj (hg hEq))
  have hSecond : Function.Injective second := by
    intro i j h
    have hEq : g (.inl (.inr (.inl i))) = g (.inl (.inr (.inl j))) := by simpa only [g,auxForm_free] using h
    exact Sum.inl.inj (Sum.inr.inj (Sum.inl.inj (hg hEq)))
  have hThird : t ≠ auxiliaryLast z first second t := by
    intro h
    have hEq : g (.inr ()) = g (.inl (.inr (.inr ()))) := by
      simp only [g,auxForm_free,auxForm_last]
      rw [show auxiliaryLast z (fun i => f (.inl i)) (fun j => f (.inr (.inl j))) (-f (.inr (.inr ()))) = t from h.symm]
      simp [t]
    cases hg hEq
  have hCharge : blockCharge raw = (z,u,v) :=
    auxiliary_unit_coordinate_charge z u v hu hv _ _ _ hFirst hSecond hThird
  let P : Triple (ZMod n) := ![univ.image first,univ.image second,{f (.inr (.inr ())),g (.inr ())}]
  have hFlip : flipThird P = raw := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · change negateSet ({f (.inr (.inr ())),g (.inr ())} : Finset (ZMod n)) = {t,auxiliaryLast z first second t}
      ext x
      simp [mem_negateSet,t,g,auxForm_last,first,second,neg_eq_iff_eq_neg]
  refine ⟨P,by rw [hFlip]; exact hCharge,fun i x hx => ?_,?_⟩
  · fin_cases i
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      change first j ∈ available 0 \ forbidden
      exact mem_sdiff.mpr (by simpa only [auxForm_free,auxPart,first] using hMem (.inl (.inl j)) (mem_univ _))
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      change second j ∈ available 1 \ forbidden
      exact mem_sdiff.mpr (by simpa only [auxForm_free,auxPart,second] using hMem (.inl (.inr (.inl j))) (mem_univ _))
    · rcases mem_insert.mp hx with rfl | hx
      · change f (.inr (.inr ())) ∈ available 2 \ forbidden
        exact mem_sdiff.mpr (by simpa only [auxForm_free,auxPart] using hMem (.inl (.inr (.inr ()))) (mem_univ _))
      · obtain rfl := mem_singleton.mp hx
        exact mem_sdiff.mpr (hMem (.inr ()) (mem_univ _))
  · rw [tripleSize,Fin.sum_univ_three]
    change (univ.image first).card+(univ.image second).card+
      ({f (.inr (.inr ())),g (.inr ())} : Finset (ZMod n)).card ≤ _
    rw [card_image_of_injective _ hFirst,card_image_of_injective _ hSecond,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
    exact (Nat.add_le_add_left ((card_insert_le _ _).trans (by simp)) _).trans hSize

end

end HarmoniousTrees.CompactDense
