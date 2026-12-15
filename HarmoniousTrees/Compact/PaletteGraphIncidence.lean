module

public import HarmoniousTrees.Compact.PalettePairForms
public import HarmoniousTrees.Compact.PaletteIncidenceBounds

@[expose] public section

/-! Weighted incidence expectations for the actual newly exposed vertices and edges. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact

variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
variable {n : ℕ} [NeZero n]

def rowPaletteTest (label : V → ZMod n) (parent : I → V) (S : Finset (ZMod n))
    (i : I) (e : Sym2 V) : Prop :=
  parent i ∉ e ∧ edgeSum label e - label (parent i) ∈ S

def columnPaletteTest (label : V → ZMod n) (parent : I → V) (S : Finset (ZMod n))
    (i : I) (x : V) : Prop :=
  label x + label (parent i) ∈ S

theorem rowPalette_new_edges_mean_le (T : SimpleGraph V) [DecidableRel T.Adj] (old new : Finset V)
    (hDisj : Disjoint old new) (slot : new ↪ Fin 4) (label : V → ZMod n) (d : ZMod n)
    (S : Finset (ZMod n)) (parent : I → V) (types : Finset I)
    (hTypes : ∀ i ∈ types, parent i ∈ old ∪ new)
    (weight : I → ℝ) (hWeight : ∀ i, 0 ≤ weight i)
    (law : FiniteLaw (ZMod n × ZMod n × ZMod n)) (K : ℝ) (hK : 0 ≤ K)
    (hDom : ∀ f : ZMod n × ZMod n × ZMod n → ℝ, (∀ p, 0 ≤ f p) → law.expect f ≤
      K * (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).expect f) :
    let edges := (univ : Finset (BatchEdges T old new)).image (paletteBatchEdge T old new)
    law.expect (fun p => paletteIncidenceScore types edges weight
      (rowPaletteTest (extendQuartet new slot label d p) parent S)) ≤
      (K * (2 * S.card / n)) * edges.card * ∑ i ∈ types, weight i := by
  classical
  intro edges
  apply paletteIncidenceScore_expect_le types edges weight hWeight _ d S _ law K hK hDom
  intro i hi e he
  obtain ⟨e₀, _, rfl⟩ := mem_image.mp he
  rcases mem_union.mp (hTypes i hi) with hOld | hNew
  · obtain ⟨probe, h⟩ := new_colour_old_parent_probe T old new hDisj slot label d e₀ ⟨parent i, hOld⟩
    exact ⟨probe, fun p hp => h p ▸ hp.2⟩
  · by_cases hIncident : parent i ∈ paletteBatchEdge T old new e₀
    · exact ⟨.translated 0 0, fun _ hp => (hp.1 hIncident).elim⟩
    · obtain ⟨probe, h⟩ := simultaneous_colour_probe T old new hDisj slot label d e₀
        ⟨parent i, hNew⟩ hIncident
      exact ⟨probe, fun p hp => h p ▸ hp.2⟩

theorem rowPalette_new_type_mean_le (T : SimpleGraph V) [DecidableRel T.Adj] (old new : Finset V)
    (hDisj : Disjoint old new) (slot : new ↪ Fin 4) (label : V → ZMod n) (d : ZMod n)
    (S : Finset (ZMod n)) (parent : I → V) (types : Finset I)
    (hTypes : ∀ i ∈ types, parent i ∈ new)
    (weight : I → ℝ) (hWeight : ∀ i, 0 ≤ weight i)
    (law : FiniteLaw (ZMod n × ZMod n × ZMod n)) (K : ℝ) (hK : 0 ≤ K)
    (hDom : ∀ f : ZMod n × ZMod n × ZMod n → ℝ, (∀ p, 0 ≤ f p) → law.expect f ≤
      K * (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).expect f) :
    law.expect (fun p => paletteIncidenceScore types (paletteExposedEdges T old) weight
      (rowPaletteTest (extendQuartet new slot label d p) parent S)) ≤
      (K * (2 * S.card / n)) * (paletteExposedEdges T old).card * ∑ i ∈ types, weight i := by
  apply paletteIncidenceScore_expect_le types (paletteExposedEdges T old) weight hWeight _ d S _ law K hK hDom
  intro i hi e he
  obtain ⟨probe, h⟩ := old_colour_new_parent_probe T old new hDisj slot label d e he ⟨parent i, hTypes i hi⟩
  exact ⟨probe, fun p hp => h p ▸ hp.2⟩

theorem columnPalette_new_labels_mean_le (old new : Finset V)
    (hDisj : Disjoint old new) (slot : new ↪ Fin 4) (label : V → ZMod n) (d : ZMod n)
    (S : Finset (ZMod n)) (parent : I → V) (types : Finset I)
    (hTypes : ∀ i ∈ types, parent i ∈ old ∪ new)
    (weight : I → ℝ) (hWeight : ∀ i, 0 ≤ weight i)
    (law : FiniteLaw (ZMod n × ZMod n × ZMod n)) (K : ℝ) (hK : 0 ≤ K)
    (hDom : ∀ f : ZMod n × ZMod n × ZMod n → ℝ, (∀ p, 0 ≤ f p) → law.expect f ≤
      K * (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).expect f) :
    law.expect (fun p => paletteIncidenceScore types new weight
      (columnPaletteTest (extendQuartet new slot label d p) parent S)) ≤
      (K * (2 * S.card / n)) * new.card * ∑ i ∈ types, weight i := by
  apply paletteIncidenceScore_expect_le types new weight hWeight _ d S _ law K hK hDom
  intro i hi x hx
  rcases mem_union.mp (hTypes i hi) with h | h
  · obtain ⟨probe, hProbe⟩ := new_label_old_parent_probe old new hDisj slot label d ⟨x, hx⟩ ⟨parent i, h⟩
    exact ⟨probe, fun p hp => hProbe p ▸ hp⟩
  · obtain ⟨probe, hProbe⟩ := simultaneous_label_probe new slot label d ⟨x, hx⟩ ⟨parent i, h⟩
    exact ⟨probe, fun p hp => hProbe p ▸ hp⟩

theorem columnPalette_new_type_mean_le (old new : Finset V)
    (hDisj : Disjoint old new) (slot : new ↪ Fin 4) (label : V → ZMod n) (d : ZMod n)
    (S : Finset (ZMod n)) (parent : I → V) (types : Finset I)
    (hTypes : ∀ i ∈ types, parent i ∈ new)
    (weight : I → ℝ) (hWeight : ∀ i, 0 ≤ weight i)
    (law : FiniteLaw (ZMod n × ZMod n × ZMod n)) (K : ℝ) (hK : 0 ≤ K)
    (hDom : ∀ f : ZMod n × ZMod n × ZMod n → ℝ, (∀ p, 0 ≤ f p) → law.expect f ≤
      K * (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).expect f) :
    law.expect (fun p => paletteIncidenceScore types old weight
      (columnPaletteTest (extendQuartet new slot label d p) parent S)) ≤
      (K * (2 * S.card / n)) * old.card * ∑ i ∈ types, weight i := by
  apply paletteIncidenceScore_expect_le types old weight hWeight _ d S _ law K hK hDom
  intro i hi x hx
  obtain ⟨probe, h⟩ := old_label_new_parent_probe old new hDisj slot label d ⟨x, hx⟩ ⟨parent i, hTypes i hi⟩
  exact ⟨probe, fun p hp => h p ▸ hp⟩

end HarmoniousTrees.Compact
