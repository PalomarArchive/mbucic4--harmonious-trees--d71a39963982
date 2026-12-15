module

public import HarmoniousTrees.Compact.PaletteIncidenceProcess
public import HarmoniousTrees.Compact.PaletteGraphCaps

@[expose] public section

/-! Conditional means and caps for the newly counted pairs in one core batch. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {n : ℕ} [NeZero n]

theorem palette_row_batch_mean_le (T : SimpleGraph V) [DecidableRel T.Adj]
    (old new : Finset V) (hDisj : Disjoint old new) (slot : new ↪ Fin 4) (label : V → ZMod n)
    (d : ZMod n) (parent : I → V) (S : Finset (ZMod n))
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (law : FiniteLaw (ZMod n × ZMod n × ZMod n))
    (K : ℝ) (hK : 0 ≤ K)
    (hDom : ∀ f : ZMod n × ZMod n × ZMod n → ℝ, (∀ p, 0 ≤ f p) → law.expect f ≤
      K * (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).expect f) :
    let known := paletteTypesAt parent old
    let fresh := paletteTypesAt parent new
    let seen := paletteExposedEdges T old
    let added := (univ : Finset (BatchEdges T old new)).image (paletteBatchEdge T old new)
    law.expect (fun p => paletteIncidenceIncrement known fresh seen added μ
      (rowPaletteTest (extendQuartet new slot label d p) parent S)) ≤
      (K * (2 * S.card / n)) * paletteIncidenceBatchMass known fresh seen added μ := by
  classical
  intro known fresh seen added
  have hKnown : ∀ i ∈ known, parent i ∈ old := fun _ h => (mem_filter.mp h).2
  have hFresh : ∀ i ∈ fresh, parent i ∈ new := fun _ h => (mem_filter.mp h).2
  have hA := rowPalette_new_edges_mean_le T old new hDisj slot label d S parent known
    (fun i hi => mem_union_left _ (hKnown i hi)) μ hμ law K hK hDom
  have hB := rowPalette_new_type_mean_le T old new hDisj slot label d S parent fresh hFresh μ hμ law K hK hDom
  have hC := rowPalette_new_edges_mean_le T old new hDisj slot label d S parent fresh
    (fun i hi => mem_union_right _ (hFresh i hi)) μ hμ law K hK hDom
  dsimp only [paletteIncidenceIncrement, paletteIncidenceBatchMass]
  simp only [FiniteLaw.expect_add]
  exact (add_le_add (add_le_add hA hB) hC).trans_eq (by ring)

theorem palette_column_batch_mean_le (old new : Finset V) (hDisj : Disjoint old new)
    (slot : new ↪ Fin 4) (label : V → ZMod n) (d : ZMod n) (parent : I → V) (S : Finset (ZMod n))
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (law : FiniteLaw (ZMod n × ZMod n × ZMod n))
    (K : ℝ) (hK : 0 ≤ K)
    (hDom : ∀ f : ZMod n × ZMod n × ZMod n → ℝ, (∀ p, 0 ≤ f p) → law.expect f ≤
      K * (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).expect f) :
    let known := paletteTypesAt parent old
    let fresh := paletteTypesAt parent new
    law.expect (fun p => paletteIncidenceIncrement known fresh old new μ
      (columnPaletteTest (extendQuartet new slot label d p) parent S)) ≤
      (K * (2 * S.card / n)) * paletteIncidenceBatchMass known fresh old new μ := by
  classical
  intro known fresh
  have hKnown : ∀ i ∈ known, parent i ∈ old := fun _ h => (mem_filter.mp h).2
  have hFresh : ∀ i ∈ fresh, parent i ∈ new := fun _ h => (mem_filter.mp h).2
  have hA := columnPalette_new_labels_mean_le old new hDisj slot label d S parent known
    (fun i hi => mem_union_left _ (hKnown i hi)) μ hμ law K hK hDom
  have hB := columnPalette_new_type_mean_le old new hDisj slot label d S parent fresh hFresh μ hμ law K hK hDom
  have hC := columnPalette_new_labels_mean_le old new hDisj slot label d S parent fresh
    (fun i hi => mem_union_right _ (hFresh i hi)) μ hμ law K hK hDom
  dsimp only [paletteIncidenceIncrement, paletteIncidenceBatchMass]
  simp only [FiniteLaw.expect_add]
  exact (add_le_add (add_le_add hA hB) hC).trans_eq (by ring)

theorem palette_row_batch_cap (T : SimpleGraph V) [DecidableRel T.Adj]
    (old new : Finset V) (hDisj : Disjoint old new) (slot : new ↪ Fin 4) (label : V → ZMod n)
    (hPast : RainbowOn T old label) (d : ZMod n) (p : ZMod n × ZMod n × ZMod n)
    (r : ℕ) (centre step : ZMod n) (parent : I ↪ V) (μ : I → ℝ) {M : ℝ} {B : ℕ}
    (hM : 0 ≤ M) (hμ : ∀ i, μ i ≤ M)
    (hLabels : ∀ b, (old.image label ∩ shiftSegment r b step).card ≤ B)
    (hColours : ∀ b, (batchOldColours T old label ∩ shiftSegment r b step).card ≤ B) :
    let known := paletteTypesAt parent old
    let fresh := paletteTypesAt parent new
    let seen := paletteExposedEdges T old
    let added := (univ : Finset (BatchEdges T old new)).image (paletteBatchEdge T old new)
    paletteIncidenceIncrement known fresh seen added μ
      (rowPaletteTest (extendQuartet new slot label d p) parent (shiftSegment r centre step)) ≤
      ((added.card : ℝ) * B + (fresh.card : ℝ) * B + (fresh.card : ℝ) * added.card) * M := by
  classical
  intro known fresh seen added
  have hA := rowPalette_old_type_new_edges_cap T old new hDisj slot label hPast d p r centre step
    parent known (fun _ h => (mem_filter.mp h).2) μ hM (fun i _ => hμ i) hLabels added
  have hB := rowPalette_new_type_old_edges_cap T old new hDisj slot label hPast d p r centre step
    parent fresh μ hM (fun i _ => hμ i) hColours
  have hC := paletteIncidenceScore_row_le fresh added μ
    (rowPaletteTest (extendQuartet new slot label d p) parent (shiftSegment r centre step))
    hM (fun i _ => hμ i) (fun i _ => card_filter_le _ _)
  unfold paletteIncidenceIncrement
  exact (add_le_add (add_le_add hA hB) hC).trans_eq (by ring)

theorem palette_column_batch_cap (T : SimpleGraph V) (old new : Finset V)
    (hDisj : Disjoint old new) (slot : new ↪ Fin 4) (label : V → ZMod n)
    (hPast : RainbowOn T old label) (d : ZMod n) (p : ZMod n × ZMod n × ZMod n)
    (r : ℕ) (centre step : ZMod n) (parent : I ↪ V) (μ : I → ℝ) {M : ℝ} {B : ℕ}
    (hM : 0 ≤ M) (hμ : ∀ i, μ i ≤ M)
    (hLabels : ∀ b, (old.image label ∩ shiftSegment r b step).card ≤ B) :
    let known := paletteTypesAt parent old
    let fresh := paletteTypesAt parent new
    paletteIncidenceIncrement known fresh old new μ
      (columnPaletteTest (extendQuartet new slot label d p) parent (shiftSegment r centre step)) ≤
      ((new.card : ℝ) * B + (fresh.card : ℝ) * B + (fresh.card : ℝ) * new.card) * M := by
  classical
  intro known fresh
  have hA := columnPalette_old_type_new_vertices_cap T old new hDisj slot label hPast d p r centre step
    parent known (fun _ h => (mem_filter.mp h).2) μ hM (fun i _ => hμ i) hLabels
  have hB := columnPalette_new_type_old_vertices_cap old new hDisj slot label hPast.1 d p r centre step
    parent fresh μ hM (fun i _ => hμ i) hLabels
  have hC := paletteIncidenceScore_row_le fresh new μ
    (columnPaletteTest (extendQuartet new slot label d p) parent (shiftSegment r centre step))
    hM (fun i _ => hμ i) (fun _ _ => card_filter_le _ _)
  unfold paletteIncidenceIncrement
  exact (add_le_add (add_le_add hA hB) hC).trans_eq (by ring)

end HarmoniousTrees.Compact
