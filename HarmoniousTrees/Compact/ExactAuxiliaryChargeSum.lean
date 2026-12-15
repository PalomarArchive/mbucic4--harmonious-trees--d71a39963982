module

public import HarmoniousTrees.Compact.ExactOccurrenceCharges
public import HarmoniousTrees.Compact.ExactPhysicalPartition

@[expose] public section

/-! A valid row's auxiliary charges cancel exactly its input's charge. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

open DenseExact HallPaige CubeTransfers

noncomputable section

variable {n b : ℕ} [NeZero n] {R : Triple (ZMod n)}

def ReserveRelationLibrary.auxSymbolCharge (L : ReserveRelationLibrary R) :
    ExactSymbol L.d → ExpandedCharge n (Fin 2)
  | .input _ => 0
  | .digit j _ => digitSymbol j
  | .coordinate k _ => integerSymbol k

def ReserveRelationLibrary.rowInputCharge (L : ReserveRelationLibrary R) :
    ExactRelationRow L.d b (Fin 2) → ExpandedCharge n (Fin 2)
  | .inl x => (L.label x,L.coordinate x)
  | .inr _ => 0

theorem ReserveRelationLibrary.auxRow_charge (L : ReserveRelationLibrary R) (hb : n < 2^b)
    (row : ExactRelationRow L.d b (Fin 2)) :
    exactRowSum L.label L.coordinate (fun x => L.auxSymbolCharge (.input x))
      (fun j x => L.auxSymbolCharge (.digit j x))
      (fun k x => L.auxSymbolCharge (.coordinate k x)) row = -L.rowInputCharge row := by
  have hFull := exact_row_charge_zero L.label L.coordinate hb row
  cases row with
  | inl x =>
    simp only [exactRowSum,ReserveRelationLibrary.auxSymbolCharge,ReserveRelationLibrary.rowInputCharge]
    rw [exactRowSum] at hFull
    linear_combination hFull
  | inr row =>
    rcases row with x | ⟨j,x⟩ | ⟨l,e⟩ | ⟨j,e⟩ <;>
      simpa only [exactRowSum,ReserveRelationLibrary.auxSymbolCharge,ReserveRelationLibrary.rowInputCharge,neg_zero] using hFull

theorem ReserveRelationLibrary.auxiliaryOccurrences_in_row (L : ReserveRelationLibrary R)
    (hb : n < 2^b) (t : ExactRowToken L.d b) (ht : t ∈ L.tokens b) :
    (∑ o ∈ (L.occurrences b).filter (fun o => o.1=t),
      signedCharge (occurrenceTerm L.label L.coordinate o).2 (L.symbolCharge (occurrenceTerm L.label L.coordinate o).1)) =
      -expandedToCharge (L.rowInputCharge t.1) := by
  classical
  let term : L.Occurrence b → ExactSymbol L.d × Bool := occurrenceTerm L.label L.coordinate
  let U : Finset (Fin (exactTokenTerms L.label L.coordinate t).length) := univ
  let occurs (i : Fin (exactTokenTerms L.label L.coordinate t).length) : L.Occurrence b := ⟨t,i⟩
  let hasCharge (i : Fin (exactTokenTerms L.label L.coordinate t).length) : Prop :=
    (occurrenceTerm L.label L.coordinate (⟨t,i⟩ : L.Occurrence b)).1.IsAuxiliary
  have hIndex : Function.Injective occurs := fun _ _ he => eq_of_heq ((Sigma.mk.inj_iff.mp he).2)
  have hSet : (L.occurrences b).filter (fun o => o.1=t) = (U.filter hasCharge).image occurs := by
    ext ⟨row,i⟩
    constructor
    · intro ho
      obtain ⟨ho,hEq⟩ := mem_filter.mp ho
      change row=t at hEq
      subst row
      refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      simpa only [hasCharge] using (mem_filter.mp ho).2
    · rintro ho
      obtain ⟨j,hj,he⟩ := mem_image.mp ho
      cases he
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sigma.mpr ⟨ht,mem_univ _⟩,?_⟩,rfl⟩
      simpa only [hasCharge] using (mem_filter.mp hj).2
  rw [hSet,sum_image hIndex.injOn,sum_filter]
  have hRewrite (i : Fin (exactTokenTerms L.label L.coordinate t).length) :
      (if hasCharge i then signedCharge (term (occurs i)).2 (L.symbolCharge (term (occurs i)).1) else 0) =
      expandedToCharge (signedCharge (term (occurs i)).2 (L.auxSymbolCharge (term (occurs i)).1)) := by
    simp only [hasCharge,term,occurs]
    generalize hTerm : occurrenceTerm L.label L.coordinate (⟨t,i⟩ : L.Occurrence b) = item
    obtain ⟨symbol,s⟩ := item
    cases symbol <;> cases s <;> simp [ExactSymbol.IsAuxiliary,signedCharge,ReserveRelationLibrary.symbolCharge,
      ReserveRelationLibrary.auxSymbolCharge,ExactSymbol.expandedCharge]
  have hSum := sum_congr (s₁ := U) (s₂ := U) rfl (fun i _ => hRewrite i)
  change (∑ i ∈ U, if hasCharge i then signedCharge (term (occurs i)).2 (L.symbolCharge (term (occurs i)).1) else 0) = _
  rw [hSum]
  rw [← map_sum]
  have hList : (∑ i ∈ U, signedCharge (term (occurs i)).2 (L.auxSymbolCharge (term (occurs i)).1)) =
      ((exactTokenTerms L.label L.coordinate t).map (fun u => signedCharge u.2 (L.auxSymbolCharge u.1))).sum := by
    rw [show U = univ from rfl,← List.sum_ofFn]
    conv_rhs => rw [← List.ofFn_get (exactTokenTerms L.label L.coordinate t),List.map_ofFn]
    rfl
  rw [hList,exact_token_generic_charge,L.auxRow_charge hb]
  by_cases hi : ∃ x, t.1 = Sum.inl x
  · obtain ⟨x,hx⟩ := hi
    simp [(mem_filter.mp ht).2 x hx |>.2,signedCharge]
  · have hRowZero : L.rowInputCharge t.1 = 0 := by
      generalize hEq : t.1 = row
      cases row with
      | inl x => exact (hi ⟨x,hEq⟩).elim
      | inr row => rfl
    simp [hRowZero,signedCharge]

end

end HarmoniousTrees.CompactDense
