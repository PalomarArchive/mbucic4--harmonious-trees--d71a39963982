module

public import HarmoniousTrees.DenseMatching
public import HarmoniousTrees.HallPaigeAssembly

@[expose] public section

/-! Convert fresh sets and balanced blocks between positive-color and zero-sum coordinates. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

open DenseExact HallPaige

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem flipThird_card (P : Triple G) (i : Fin 3) : (flipThird P i).card = (P i).card := by
  fin_cases i <;> simp [flipThird]

theorem flipThird_size (P : Triple G) : tripleSize (flipThird P) = tripleSize P := by
  simp only [tripleSize,flipThird_card]

theorem flipThird_mono {P Q : Triple G} (h : ∀ i, P i ⊆ Q i) :
    ∀ i, flipThird P i ⊆ flipThird Q i := by
  intro i
  fin_cases i
  · exact h _
  · exact h _
  · intro x hx
    exact (mem_negateSet _ _).mpr (h _ ((mem_negateSet _ _).mp hx))

theorem flipThird_union (P Q : Triple G) :
    flipThird (fun i => P i ∪ Q i) = (fun i => flipThird P i ∪ flipThird Q i) := by
  funext i
  fin_cases i <;> first | rfl | ext x; simp [flipThird,mem_negateSet]

theorem flipThird_sdiff (P Q : Triple G) :
    flipThird (fun i => P i \ Q i) = (fun i => flipThird P i \ flipThird Q i) := by
  funext i
  fin_cases i <;> first | rfl | ext x; simp [flipThird,mem_negateSet]

theorem zero_sum_coordinateImages {I : Type*} [Fintype I] (P : Fin 3 → I → G)
    (hInj : ∀ i, Function.Injective (P i)) (h : BalancedZero (flipThird (fun i => univ.image (P i)))) :
    (∑ i, (P 0 i+P 1 i-P 2 i)) = 0 := by
  have hSum := h.2
  rw [Fin.sum_univ_three] at hSum
  change (∑ x ∈ univ.image (P 0), x)+(∑ x ∈ univ.image (P 1), x)+
    (∑ x ∈ negateSet (univ.image (P 2)), x) = 0 at hSum
  rw [show negateSet (univ.image (P 2)) = univ.image (fun x => -P 2 x) by rw [negateSet,image_image]; rfl] at hSum
  have hNeg : Function.Injective (fun x : I => -P 2 x) := neg_injective.comp (hInj 2)
  rw [sum_image (hInj 0).injOn,sum_image (hInj 1).injOn,
    sum_image hNeg.injOn] at hSum
  simpa only [sum_add_distrib,sum_sub_distrib,sum_neg_distrib,sub_eq_add_neg] using hSum

end HarmoniousTrees.CompactDense
