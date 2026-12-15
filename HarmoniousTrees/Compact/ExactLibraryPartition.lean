module

public import HarmoniousTrees.Compact.ExactReserveRelations
public import HarmoniousTrees.Compact.ExactOccurrenceSum
public import HarmoniousTrees.Compact.ExactCopyPartition

@[expose] public section

/-! Turn reserve row cancellation into a partition with one copy of every selected input. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

open DenseExact HallPaige CubeTransfers

noncomputable section

variable {n b : ℕ} [NeZero n] {R : Triple (ZMod n)}

def ReserveRelationLibrary.tokens (L : ReserveRelationLibrary R) (b : ℕ) :
    Finset (ExactRowToken L.d b) :=
  univ.filter (fun t => ∀ x, t.1 = Sum.inl x → x ∈ Set.range L.place ∧ t.2.2 = true)

abbrev ReserveRelationLibrary.Occurrence (L : ReserveRelationLibrary R) (b : ℕ) :=
  RowOccurrence L.label L.coordinate b

def ReserveRelationLibrary.occurrences (L : ReserveRelationLibrary R) (b : ℕ) :
    Finset (L.Occurrence b) := auxiliaryOccurrences L.label L.coordinate (L.tokens b)

abbrev ReserveRelationLibrary.BlockIndex (L : ReserveRelationLibrary R) (b : ℕ) :=
  ExactRowToken L.d b ⊕ (L.Occurrence b × L.Occurrence b)

def ReserveRelationLibrary.auxiliaryBlock (L : ReserveRelationLibrary R) (b : ℕ) :
    L.BlockIndex b → Finset (L.Occurrence b × Bool) :=
  auxiliaryCopiesBlock (L.occurrences b) Sigma.fst
    (fun o => (occurrenceTerm L.label L.coordinate o).2)

def ReserveRelationLibrary.inputToken (L : ReserveRelationLibrary R) (b : ℕ)
    (v : taggedVertices R) : ExactRowToken L.d b :=
  ⟨Sum.inl (L.place v),(0 : Fin 1),true⟩

theorem ReserveRelationLibrary.inputToken_injective (L : ReserveRelationLibrary R) (b : ℕ) :
    Function.Injective (L.inputToken b) := by
  intro x y h
  apply L.place.injective
  exact Sum.inl.inj (congrArg Sigma.fst h)

theorem ReserveRelationLibrary.eq_inputToken (L : ReserveRelationLibrary R)
    (v : taggedVertices R) (t : ExactRowToken L.d b) (hRow : t.1 = Sum.inl (L.place v))
    (hSign : t.2.2 = true) : t = L.inputToken b v := by
  obtain ⟨row,x,s⟩ := t
  change row = Sum.inl (L.place v) at hRow
  change s = true at hSign
  subst row
  subst s
  change Fin 1 at x
  have hx : x = (0 : Fin 1) := Subsingleton.elim _ _
  rw [hx]
  rfl

theorem ReserveRelationLibrary.inputToken_mem (L : ReserveRelationLibrary R) (b : ℕ)
    (v : taggedVertices R) : L.inputToken b v ∈ L.tokens b := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,fun x h => ⟨⟨v,?_⟩,rfl⟩⟩
  exact Sum.inl.inj h

/-- A fixed library comes with a disjoint selection of blocks for every balanced
reserve subset, covering all the auxiliary copies and exactly the required inputs. -/
theorem exists_partitioning_reserve_library (R : Triple (ZMod n)) (hR : 0 < (taggedVertices R).card)
    {b : ℕ} (hb : n < 2^b) :
    ∃ L : ReserveRelationLibrary R, ∀ S : Triple (ZMod n), BalancedZero S → (∀ i, S i ⊆ R i) →
      ∃ chosen : Finset (L.BlockIndex b),
        (∀ t, Sum.inl t ∈ chosen → t ∈ L.tokens b) ∧
        (∀ p q, Sum.inr (p,q) ∈ chosen → p ∈ L.occurrences b ∧ q ∈ L.occurrences b ∧
          (occurrenceTerm L.label L.coordinate p).1 = (occurrenceTerm L.label L.coordinate q).1) ∧
        (∀ v, Sum.inl (L.inputToken b v) ∈ chosen ↔ v.val ∈ taggedVertices S) ∧
        Set.PairwiseDisjoint (chosen : Set (L.BlockIndex b)) (L.auxiliaryBlock b) ∧
        chosen.biUnion (L.auxiliaryBlock b) = L.occurrences b ×ˢ (univ : Finset Bool) := by
  classical
  obtain ⟨L,hL⟩ := exists_relation_library_for_reserve R hR hb
  refine ⟨L,fun S hS hSub => ?_⟩
  obtain ⟨rows,hIn,hCover,hSum⟩ := hL S hS hSub
  have hRows : rows ⊆ L.tokens b := by
    intro t ht
    refine mem_filter.mpr ⟨mem_univ _,fun x he => ?_⟩
    obtain ⟨⟨v,_,hv⟩,hs⟩ := hIn t ht x he
    exact ⟨⟨v,hv⟩,hs⟩
  have hFormal (digits : ℕ → Cube L.d → ℤ) (coords : Fin 2 → Cube L.d → ℤ) :
      (∑ t ∈ rows, signedValue t.2.2
        (exactRowValue L.label L.coordinate (fun _ => 0) digits coords t.1)) = 0 := by
    rw [hSum]
    simp
  let sym (o : L.Occurrence b) := (occurrenceTerm L.label L.coordinate o).1
  let sign (o : L.Occurrence b) := (occurrenceTerm L.label L.coordinate o).2
  have hCancel (a : ExactSymbol L.d) :
      (∑ o ∈ (L.occurrences b).filter (fun o => o.1 ∈ rows ∧ sym o=a),
        if sign o then (1 : ℤ) else -1) = 0 := by
    by_cases h : ∀ c, a ≠ ExactSymbol.input c
    · exact auxiliary_occurrence_cancellation L.label L.coordinate _ rows hRows hFormal a h
    · push Not at h
      obtain ⟨x,rfl⟩ := h
      have hEmpty : (L.occurrences b).filter
          (fun o => o.1 ∈ rows ∧ sym o=ExactSymbol.input x) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro o ho
        obtain ⟨ha,_,hs⟩ := mem_filter.mp ho
        have hNot := (mem_filter.mp ha).2
        change (occurrenceTerm L.label L.coordinate o).1 = ExactSymbol.input x at hs
        rw [hs] at hNot
        exact hNot
      rw [hEmpty,sum_empty]
  obtain ⟨chosen,hChosen,hPairs,hDisj,hUnion⟩ := partition_auxiliary_copies
    (L.occurrences b) rows Sigma.fst sym sign hCancel
  refine ⟨chosen,fun t ht => hRows ((hChosen t).mp ht),hPairs,fun v => ?_,hDisj,hUnion⟩
  rw [hChosen]
  constructor
  · intro ht
    obtain ⟨⟨u,hu,he⟩,_⟩ := hIn _ ht (L.place v) rfl
    rwa [L.place.injective he] at hu
  · intro hv
    obtain ⟨t,ht,he⟩ := hCover v hv
    have hSign := (hIn t ht _ he).2
    rwa [← L.eq_inputToken v t he hSign]

end

end HarmoniousTrees.CompactDense
