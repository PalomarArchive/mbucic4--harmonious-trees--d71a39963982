module

public import HarmoniousTrees.Compact.ExactCharge
public import HarmoniousTrees.ReserveMarking
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! Place the tagged reserve vertices at distinct Boolean cube vertices. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

open DenseExact HallPaige CubeTransfers

noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem exists_reserve_cube (R : Triple G) (hNonempty : 0 < (taggedVertices R).card) :
    ∃ (d : ℕ) (place : taggedVertices R ↪ Cube d) (value : Cube d → Charge G),
      Fintype.card (Cube d) ≤ 2*(taggedVertices R).card ∧
      (∀ v : taggedVertices R, value (place v) = vertexCharge v.val) ∧
      (∀ x ∉ Set.range place, value x = 0) ∧
      ∀ S : Triple G, BalancedZero S → (∀ i, S i ⊆ R i) →
        ∃ r : Cube d → ℤ,
          (∀ x, (r x = 1 ↔ ∃ v : taggedVertices R, v.val ∈ taggedVertices S ∧ place v = x) ∧
            (r x = 0 ∨ r x = 1)) ∧
          (∑ x, r x • value x) = 0 := by
  classical
  let H := (taggedVertices R).card
  have hCube : ∃ d : ℕ, H ≤ 2^d ∧ 2^d ≤ 2*H := by
    refine ⟨Nat.log 2 H+1,(Nat.lt_pow_succ_log_self (by decide : 1 < 2) H).le,?_⟩
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (Nat.ne_of_gt hNonempty))
  obtain ⟨d,hLower,hUpperBound⟩ := hCube
  have hPlace : Fintype.card (taggedVertices R) ≤ Fintype.card (Cube d) := by
    rw [ReserveMarking.card_cube,Fintype.card_coe]
    exact hLower
  obtain ⟨place⟩ : Nonempty (taggedVertices R ↪ Cube d) :=
    Function.Embedding.nonempty_of_card_le hPlace
  let value (x : Cube d) : Charge G := if hx : x ∈ Set.range place then vertexCharge hx.choose.val else 0
  have hVal (v : taggedVertices R) : value (place v) = vertexCharge v.val := by
    have hAt : place v ∈ Set.range place := ⟨v,rfl⟩
    simp only [value,dite_eq_left hAt]
    rw [place.injective hAt.choose_spec]
  have hUpper : Fintype.card (Cube d) ≤ 2*H := by
    rw [ReserveMarking.card_cube]
    exact hUpperBound
  refine ⟨d,place,value,hUpper,hVal,fun x hx => by simp only [value,dite_eq_right hx],?_⟩
  intro S hBal hSub
  let inputs := (univ : Finset (taggedVertices R)).filter (fun v => v.val ∈ taggedVertices S)
  let r (x : Cube d) : ℤ := if x ∈ inputs.image place then 1 else 0
  have hInputs : inputs.image Subtype.val = taggedVertices S := by
    ext ⟨i,x⟩
    constructor
    · intro hx
      obtain ⟨v,hv,he⟩ := mem_image.mp hx
      exact he ▸ (mem_filter.mp hv).2
    · intro hx
      have hTag : (i,x) ∈ taggedVertices R :=
        (mem_taggedVertices _ _ _).mpr (hSub i ((mem_taggedVertices _ _ _).mp hx))
      exact mem_image.mpr ⟨⟨(i,x),hTag⟩,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  have hSelected (x : Cube d) : r x = 1 ↔ x ∈ inputs.image place := by
    by_cases hx : x ∈ inputs.image place
    · simp only [r,ite_eq_left hx,hx]
    · simp only [r,ite_eq_right hx,hx,zero_ne_one]
  have hCases (x : Cube d) : r x = 0 ∨ r x = 1 := by
    by_cases hx : x ∈ inputs.image place
    · exact Or.inr (ite_eq_left hx)
    · exact Or.inl (ite_eq_right hx)
  refine ⟨r,fun x => ⟨?_,hCases x⟩,?_⟩
  · rw [hSelected]
    simp only [inputs, mem_image,mem_filter,mem_univ,true_and]
  have hTerms (x : Cube d) : r x • value x = if x ∈ inputs.image place then value x else 0 := by
    by_cases hx : x ∈ inputs.image place
    · simp only [r,ite_eq_left hx,one_zsmul]
    · simp only [r,ite_eq_right hx,zero_zsmul]
  rw [show (∑ x, r x • value x) = ∑ x ∈ inputs.image place, value x by
    simp_rw [hTerms]
    rw [← sum_filter]
    have hSet : univ.filter (fun x => x ∈ inputs.image place) = inputs.image place := by
      ext x
      simp only [mem_filter,mem_univ,true_and]
    rw [hSet]]
  rw [sum_image place.injective.injOn]
  simp only [hVal]
  rw [← sum_image (Subtype.val_injective.injOn),hInputs,← blockCharge]
  exact (balanced_iff_charge_zero S).mp hBal

end

end HarmoniousTrees.CompactDense
