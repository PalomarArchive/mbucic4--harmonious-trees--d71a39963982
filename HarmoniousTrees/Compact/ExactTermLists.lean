module

public import HarmoniousTrees.Compact.ExactRelationTable

@[expose] public section

/-! Expand reserve rows into lists of signed input and auxiliary occurrences. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

open CubeTransfers DigitTrades

noncomputable section

variable {d b n : ℕ}

inductive ExactSymbol (d : ℕ) : Type
  | input (x : Cube d)
  | digit (j : ℕ) (x : Cube d)
  | coordinate (k : Fin 2) (x : Cube d)

def ExactSymbol.evaluate (input : Cube d → ℤ) (digits : ℕ → Cube d → ℤ)
    (coords : Fin 2 → Cube d → ℤ) : ExactSymbol d → ℤ
  | .input x => input x
  | .digit j x => digits j x
  | .coordinate k x => coords k x

def exactRowTerms (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ) :
    ExactRelationRow d b (Fin 2) → List (ExactSymbol d × ℤ)
  | .inl x => [(ExactSymbol.input x,1)] ++
      List.ofFn (fun j : Fin b => (.digit j x,-(digit 2 (a x).val j.val : ℤ))) ++
      List.ofFn (fun k : Fin 2 => (.coordinate k x,-w x k))
  | .inr (.inl x) => List.ofFn (fun j : Fin b => (.digit j x,digit 2 n j.val))
  | .inr (.inr (.inl (j,x))) => [(.digit j x,2),(.digit (j.val+1) x,-1)]
  | .inr (.inr (.inr (.inl (k,e)))) => [(.coordinate k e.val.2,1),(.coordinate k e.val.1,-1)]
  | .inr (.inr (.inr (.inr (j,e)))) => [(.digit j e.val.2,1),(.digit j e.val.1,-1)]

theorem exact_row_terms_evaluate (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ)
    (input : Cube d → ℤ) (digits : ℕ → Cube d → ℤ) (coords : Fin 2 → Cube d → ℤ)
    (row : ExactRelationRow d b (Fin 2)) :
    ((exactRowTerms a w row).map (fun u => u.2 * ExactSymbol.evaluate input digits coords u.1)).sum =
      exactRowValue a w input digits coords row := by
  rcases row with x | x | ⟨j,x⟩ | ⟨k,e⟩ | ⟨j,e⟩
  · simp only [exactRowTerms,exactRowValue,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,List.map_ofFn,List.sum_ofFn,ExactSymbol.evaluate,
      Function.comp_apply,one_mul,neg_mul,add_zero,sum_neg_distrib,sub_eq_add_neg] <;> abel
  · simp [exactRowTerms,exactRowValue,List.map_ofFn,List.sum_ofFn,ExactSymbol.evaluate]
  · simp [exactRowTerms,exactRowValue,ExactSymbol.evaluate,sub_eq_add_neg]
  · simp [exactRowTerms,exactRowValue,ExactSymbol.evaluate,sub_eq_add_neg]
  · simp [exactRowTerms,exactRowValue,ExactSymbol.evaluate,sub_eq_add_neg]

def signedTerms {U : Type*} (terms : List (U × ℤ)) : List (U × Bool) :=
  terms.flatMap (fun item => List.replicate item.2.natAbs (item.1,decide (0 ≤ item.2)))

theorem signed_terms_evaluate {U : Type*} (terms : List (U × ℤ)) (value : U → ℤ) :
    ((signedTerms terms).map (fun x => signedValue x.2 (value x.1))).sum =
      (terms.map (fun x => x.2*value x.1)).sum := by
  induction terms with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨a,c⟩ := head
    simp only [signedTerms,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      List.map_replicate,List.sum_replicate]
    rw [show ((tail.flatMap (fun item => List.replicate item.2.natAbs (item.1,decide (0 ≤ item.2)))).map
      (fun x => signedValue x.2 (value x.1))).sum = _ from ih]
    rw [nsmul_eq_mul]
    by_cases hc : 0 ≤ c
    · simp [signedValue,hc,Int.natAbs_of_nonneg hc]
    · have hf : (c.natAbs : ℤ) = -c := by rw [← Int.natAbs_neg,Int.natAbs_of_nonneg (by omega : 0 ≤ -c)]
      simp [signedValue,hc,hf]

theorem exact_signed_row_evaluates (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ)
    (input : Cube d → ℤ) (digits : ℕ → Cube d → ℤ) (coords : Fin 2 → Cube d → ℤ)
    (row : ExactRelationRow d b (Fin 2)) :
    ((signedTerms (exactRowTerms a w row)).map
      (fun u => signedValue u.2 (ExactSymbol.evaluate input digits coords u.1))).sum =
        exactRowValue a w input digits coords row :=
  (signed_terms_evaluate _ _).trans (exact_row_terms_evaluate a w input digits coords row)

end

end HarmoniousTrees.CompactDense
