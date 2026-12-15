module

public import HarmoniousTrees.Compact.ExactTokenTerms

@[expose] public section

/-! Formal cancellation as a sum over distinct indexed auxiliary occurrences. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

open CubeTransfers

noncomputable section

variable {d b n : ℕ}

abbrev RowOccurrence (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ) (b : ℕ) :=
  Σ token : ExactRowToken d b, Fin (exactTokenTerms a w token).length

def occurrenceTerm (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ)
    (o : RowOccurrence a w b) : ExactSymbol d × Bool :=
  (exactTokenTerms a w o.1).get o.2

def ExactSymbol.IsAuxiliary : ExactSymbol d → Prop
  | .input _ => False
  | _ => True

def auxiliaryOccurrences (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ)
    (keys : Finset (ExactRowToken d b)) : Finset (RowOccurrence a w b) :=
  (keys.sigma (fun _ => univ)).filter (fun o => (occurrenceTerm a w o).1.IsAuxiliary)

private theorem sum_indexed_signed_terms {U : Type*} (l : List (U × Bool)) (f : U → ℤ) :
    (∑ i : Fin l.length, signedValue (l.get i).2 (f (l.get i).1)) =
      (l.map (fun u => signedValue u.2 (f u.1))).sum := by
  rw [← List.sum_ofFn]
  conv_rhs => rw [← List.ofFn_get l,List.map_ofFn]
  rfl

theorem auxiliary_occurrence_cancellation (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ)
    (all selected : Finset (ExactRowToken d b)) (hSub : selected ⊆ all)
    (hZero : ∀ (digits : ℕ → Cube d → ℤ) (coords : Fin 2 → Cube d → ℤ),
      (∑ token ∈ selected, signedValue token.2.2
        (exactRowValue a w (fun _ => 0) digits coords token.1)) = 0)
    (u : ExactSymbol d) (hu : ∀ x, u ≠ ExactSymbol.input x) :
    (∑ o ∈ (auxiliaryOccurrences a w all).filter (fun o => o.1 ∈ selected ∧ (occurrenceTerm a w o).1=u),
      if (occurrenceTerm a w o).2 then (1 : ℤ) else -1) = 0 := by
  let digits (j : ℕ) (x : Cube d) : ℤ := if ExactSymbol.digit j x = u then 1 else 0
  let coords (k : Fin 2) (x : Cube d) : ℤ := if ExactSymbol.coordinate k x = u then 1 else 0
  let F := ExactSymbol.evaluate (fun _ => 0) digits coords
  have hF (v : ExactSymbol d) : F v = if v=u then 1 else 0 := by
    cases v
    · simp [F,ExactSymbol.evaluate,ne_comm,hu]
    · rfl
    · rfl
  have hSubset (o : RowOccurrence a w b) (ho : o.1 ∈ selected) (hSymbol : (occurrenceTerm a w o).1=u) :
      o ∈ auxiliaryOccurrences a w all := by
    apply mem_filter.mpr
    refine ⟨mem_sigma.mpr ⟨hSub ho,mem_univ _⟩,?_⟩
    rw [hSymbol]
    cases u with
    | input x => exact (hu x rfl).elim
    | digit _ _ => trivial
    | coordinate _ _ => trivial
  let S := selected.sigma (fun token => univ : ∀ token : ExactRowToken d b, Finset (Fin (exactTokenTerms a w token).length))
  have hSet : (auxiliaryOccurrences a w all).filter
      (fun o => o.1 ∈ selected ∧ (occurrenceTerm a w o).1=u) =
      S.filter (fun o => (occurrenceTerm a w o).1=u) := by
    ext o
    simp only [mem_filter,S,mem_sigma,mem_univ,and_true]
    exact ⟨fun ⟨_,ho,hu⟩ => ⟨ho,hu⟩,fun ⟨ho,hu⟩ => ⟨hSubset o ho hu,ho,hu⟩⟩
  have hEval (o : RowOccurrence a w b) :
      (if (occurrenceTerm a w o).1=u then (if (occurrenceTerm a w o).2 then (1 : ℤ) else -1) else 0) =
      signedValue (occurrenceTerm a w o).2 (F (occurrenceTerm a w o).1) := by
    rw [hF]
    by_cases he : (occurrenceTerm a w o).1=u <;> cases (occurrenceTerm a w o).2 <;> simp [signedValue,he]
  rw [hSet,sum_filter]
  simp_rw [hEval]
  rw [sum_sigma]
  simp_rw [occurrenceTerm, sum_indexed_signed_terms]
  exact (exact_token_terms_evaluate_sum a w selected (fun _ => 0) digits coords).trans (hZero digits coords)

end

end HarmoniousTrees.CompactDense
