module

public import HarmoniousTrees.Compact.ExactCharge

@[expose] public section

/-! Realise a requested auxiliary charge by fixing the final label. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

open DenseExact

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def auxiliaryLast {a b : ℕ} (z : G) (first : Fin a → G) (second : Fin b → G) (t : G) : G :=
  z-(∑ i, first i)-(∑ j, second j)-t

def auxiliaryPieces {a b : ℕ} (z : G) (first : Fin a → G) (second : Fin b → G) (t : G) : Triple G :=
  ![univ.image first,univ.image second,{t,auxiliaryLast z first second t}]

theorem auxiliary_piece_charge {a b : ℕ} (z : G)
    (first : Fin a → G) (second : Fin b → G) (t : G)
    (hI : Function.Injective first) (hJ : Function.Injective second)
    (hThird : t ≠ auxiliaryLast z first second t) :
    blockCharge (auxiliaryPieces z first second t) = (z,(a : ℤ)-2,(b : ℤ)-2) := by
  rw [blockCharge_eq,Fin.sum_univ_three]
  change ((∑ x ∈ univ.image first, x)+(∑ x ∈ univ.image second, x)+
    (∑ x ∈ ({t,auxiliaryLast z first second t} : Finset G), x),
    ((univ.image first).card : ℤ)-({t,auxiliaryLast z first second t} : Finset G).card,
    ((univ.image second).card : ℤ)-({t,auxiliaryLast z first second t} : Finset G).card) = _
  rw [sum_image hI.injOn, sum_image hJ.injOn, sum_pair hThird,
    card_image_of_injective _ hI,card_image_of_injective _ hJ,card_pair hThird,
    card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
  congr 1
  unfold auxiliaryLast
  abel

theorem auxiliary_unit_coordinate_charge (z : G) (i j : ℤ) (hi : |i| ≤ 1) (hj : |j| ≤ 1)
    (first : Fin (2+i).toNat → G) (second : Fin (2+j).toNat → G) (t : G)
    (hI : Function.Injective first) (hJ : Function.Injective second)
    (hThird : t ≠ auxiliaryLast z first second t) :
    blockCharge (auxiliaryPieces z first second t) = (z,i,j) := by
  rw [auxiliary_piece_charge z first second t hI hJ hThird]
  have hi' : 0 ≤ 2+i := by have := (abs_le.mp hi).1; omega
  have hj' : 0 ≤ 2+j := by have := (abs_le.mp hj).1; omega
  rw [Int.toNat_of_nonneg hi',Int.toNat_of_nonneg hj']
  congr 2 <;> omega

end HarmoniousTrees.CompactDense
