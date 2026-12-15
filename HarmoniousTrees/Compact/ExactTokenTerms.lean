module

public import HarmoniousTrees.Compact.ExactTermLists

@[expose] public section

/-! A signed row token records a distinct list of signed occurrences. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

open CubeTransfers

noncomputable section

variable {d b n : ℕ}

abbrev ExactRowToken (d b : ℕ) :=
  Σ row : ExactRelationRow d b (Fin 2), Fin (exactRowCapacity row) × Bool

def exactTokenTerms (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ) (token : ExactRowToken d b) :
    List (ExactSymbol d × Bool) :=
  (signedTerms (exactRowTerms a w token.1)).map (fun s => (s.1,if token.2.2 then s.2 else !s.2))

private theorem signed_list_negate {U : Type*} (terms : List (U × Bool)) (value : U → ℤ) :
    (terms.map (fun u => signedValue (!u.2) (value u.1))).sum =
      -(terms.map (fun u => signedValue u.2 (value u.1))).sum := by
  induction terms with
  | nil => simp
  | cons u tail ih =>
    rcases u with ⟨x,c⟩
    cases c <;> simp only [List.map_cons,List.sum_cons] <;> rw [ih] <;> simp [signedValue] <;> ring

theorem exact_token_terms_evaluate (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ)
    (input : Cube d → ℤ) (digits : ℕ → Cube d → ℤ) (coords : Fin 2 → Cube d → ℤ)
    (token : ExactRowToken d b) :
    ((exactTokenTerms a w token).map
      (fun u => signedValue u.2 (ExactSymbol.evaluate input digits coords u.1))).sum =
      signedValue token.2.2 (exactRowValue a w input digits coords token.1) := by
  have hEval := exact_signed_row_evaluates a w input digits coords token.1
  by_cases h : token.2.2 = true
  · simpa only [exactTokenTerms,List.map_map,Function.comp_def,h,ite_true,signedValue,Prod.eta] using hEval
  · have hFalse : token.2.2 = false := Bool.eq_false_of_not_eq_true h
    simp only [exactTokenTerms,List.map_map,Function.comp_def,hFalse,Bool.false_eq_true,ite_false]
    rw [signed_list_negate,hEval]
    simp [signedValue,hFalse]

theorem exact_token_terms_evaluate_sum (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ)
    (selected : Finset (ExactRowToken d b))
    (input : Cube d → ℤ) (digits : ℕ → Cube d → ℤ) (coords : Fin 2 → Cube d → ℤ) :
    (∑ token ∈ selected, ((exactTokenTerms a w token).map
      (fun u => signedValue u.2 (ExactSymbol.evaluate input digits coords u.1))).sum) =
      ∑ token ∈ selected, signedValue token.2.2 (exactRowValue a w input digits coords token.1) :=
  sum_congr rfl (fun token _ => exact_token_terms_evaluate a w input digits coords token)

end

end HarmoniousTrees.CompactDense
