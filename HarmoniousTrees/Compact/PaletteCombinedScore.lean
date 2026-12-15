module

public import HarmoniousTrees.Compact.PaletteCoreBatchBounds
public import HarmoniousTrees.Compact.PaletteTreeIncidences

@[expose] public section

/-! Count both directions in the same random variable for a given path segment. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact RankedAffine

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {n : ℕ} [NeZero n]

noncomputable def paletteJointIncrement (T : SimpleGraph V) [DecidableRel T.Adj]
    (old new : Finset V) (parent : I → V) (μ : I → ℝ) (S : Finset (ZMod n))
    (after : V → ZMod n) : ℝ :=
  let known := paletteTypesAt parent old
  let fresh := paletteTypesAt parent new
  let seen := paletteExposedEdges T old
  let edges := (univ : Finset (BatchEdges T old new)).image (paletteBatchEdge T old new)
  paletteIncidenceIncrement known fresh seen edges μ (rowPaletteTest after parent S) +
    paletteIncidenceIncrement known fresh old new μ (columnPaletteTest after parent S)

noncomputable def paletteJointMass (T : SimpleGraph V) [DecidableRel T.Adj]
    (old new : Finset V) (parent : I → V) (μ : I → ℝ) : ℝ :=
  let known := paletteTypesAt parent old
  let fresh := paletteTypesAt parent new
  let seen := paletteExposedEdges T old
  let edges := (univ : Finset (BatchEdges T old new)).image (paletteBatchEdge T old new)
  paletteIncidenceBatchMass known fresh seen edges μ + paletteIncidenceBatchMass known fresh old new μ

theorem paletteJointMass_nonnegative (T : SimpleGraph V) [DecidableRel T.Adj]
    (old new : Finset V) (parent : I → V) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) :
    0 ≤ paletteJointMass T old new parent μ :=
  add_nonneg (paletteIncidenceBatchMass_nonneg _ _ _ _ μ hμ) (paletteIncidenceBatchMass_nonneg _ _ _ _ μ hμ)

theorem paletteJointIncrement_mean_le (T : SimpleGraph V) [DecidableRel T.Adj]
    (old new : Finset V) (hDisj : Disjoint old new) (slot : new ↪ Fin 4) (label : V → ZMod n)
    (d : ZMod n) (parent : I → V) (S : Finset (ZMod n))
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (law : FiniteLaw (ZMod n × ZMod n × ZMod n))
    (hDom : ∀ f : ZMod n × ZMod n × ZMod n → ℝ, (∀ p, 0 ≤ f p) → law.expect f ≤
      4 * (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).expect f) :
    law.expect (fun p => paletteJointIncrement T old new parent μ S (extendQuartet new slot label d p)) ≤
      4 * (2 * S.card / n) * paletteJointMass T old new parent μ := by
  dsimp only [paletteJointIncrement, paletteJointMass]
  rw [FiniteLaw.expect_add, mul_add]
  exact add_le_add (palette_row_batch_mean_le T old new hDisj slot label d parent S μ hμ law 4 (by norm_num) hDom)
    (palette_column_batch_mean_le old new hDisj slot label d parent S μ hμ law 4 (by norm_num) hDom)

private theorem palette_half_cap {a b B : ℕ} {M : ℝ} (hM : 0 ≤ M) (hB : 1 ≤ B)
    (ha : a ≤ 32) (hb : b ≤ 4) :
    ((a : ℝ) * B + (b : ℝ) * B + b * a) * M ≤ (164 * (B : ℝ)) * M := by
  have ha' : (a : ℝ) ≤ 32 := by exact_mod_cast ha
  have hb' : (b : ℝ) ≤ 4 := by exact_mod_cast hb
  have hB' : 1 ≤ (B : ℝ) := by exact_mod_cast hB
  apply mul_le_mul_of_nonneg_right _ hM
  nlinarith [mul_le_mul hb' ha' (Nat.cast_nonneg a) (by norm_num : (0 : ℝ) ≤ 4),
    mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (α := ℝ) B),
    mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg (α := ℝ) B)]

theorem paletteJointIncrement_range (T : SimpleGraph V) [DecidableRel T.Adj]
    (old new : Finset V) (hDisj : Disjoint old new) (slot : new ↪ Fin 4) (label : V → ZMod n)
    (hPast : RainbowOn T old label) (d : ZMod n) (p : ZMod n × ZMod n × ZMod n)
    (r : ℕ) (centre step : ZMod n) (parent : I ↪ V) (μ : I → ℝ) {M : ℝ} {B : ℕ}
    (hM : 0 ≤ M) (hB : 1 ≤ B) (hμ : ∀ i, 0 ≤ μ i) (hUpper : ∀ i, μ i ≤ M)
    (hEdge : Fintype.card (BatchEdges T old new) ≤ new.card * 8)
    (hLabels : ∀ b, (old.image label ∩ shiftSegment r b step).card ≤ B)
    (hColours : ∀ b, (batchOldColours T old label ∩ shiftSegment r b step).card ≤ B) :
    let value := paletteJointIncrement T old new parent μ (shiftSegment r centre step)
      (extendQuartet new slot label d p)
    0 ≤ value ∧ value ≤ 328 * (B : ℝ) * M := by
  intro value
  have hNew : new.card ≤ 4 := by
    simpa using Fintype.card_le_of_injective slot slot.injective
  have hFresh := (paletteTypesAt_card_le parent new).trans hNew
  have hAdded : ((univ : Finset (BatchEdges T old new)).image (paletteBatchEdge T old new)).card ≤ 32 :=
    card_image_le.trans (by rw [card_univ]; omega)
  have hR := palette_row_batch_cap T old new hDisj slot label hPast d p r centre step parent μ
    hM hUpper hLabels hColours
  have hC := palette_column_batch_cap T old new hDisj slot label hPast d p r centre step parent μ
    hM hUpper hLabels
  constructor
  · exact add_nonneg (paletteIncidenceIncrement_nonneg _ _ _ _ μ hμ _)
      (paletteIncidenceIncrement_nonneg _ _ _ _ μ hμ _)
  · exact (add_le_add (hR.trans (palette_half_cap hM hB hAdded hFresh))
      (hC.trans (palette_half_cap hM hB (by omega) hFresh))).trans_eq (by ring)

theorem sum_paletteJointMass_le (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsAcyclic)
    (batch : ℕ → Finset V) (k : ℕ) (parent : I → V) (μ : I → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hTotal : ∑ i, μ i = 1)
    (hDisj : ∀ j, Disjoint (stageVertices ∅ batch j) (batch j))
    (hInd : ∀ j, ∀ u ∈ batch j, ∀ v ∈ batch j, ¬ T.Adj u v)
    (label : V → ZMod n) (hLabel : RainbowOn T (stageVertices ∅ batch k) label) :
    (∑ j ∈ range k, paletteJointMass T (stageVertices ∅ batch j) (batch j) parent μ) ≤
      2 * ((stageVertices ∅ batch k).card : ℝ) := by
  classical
  let old := stageVertices ∅ batch
  let types j := paletteTypesAt parent (old j)
  let fresh j := paletteTypesAt parent (batch j)
  let seen j := paletteExposedEdges T (old j)
  let added j := (univ : Finset (BatchEdges T (old j) (batch j))).image (paletteBatchEdge T (old j) (batch j))
  have hZero : types 0 = ∅ := by simp [types,old,stageVertices,paletteTypesAt]
  have hT' (j) : types (j+1) = types j ∪ fresh j := paletteTypesAt_union parent (old j) (batch j)
  have hd (j) : Disjoint (types j) (fresh j) := paletteTypesAt_disjoint parent _ _ (hDisj j)
  have hE (j) := paletteExposedEdges_union T (old j) (batch j) (hDisj j) (hInd j)
  have hE₀ : seen 0 = ∅ := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b => simp [seen,old,stageVertices,mem_paletteExposedEdges]
  have hA := sum_incidence_batch_masses types fresh seen added hZero hE₀ hT'
    (fun j => (hE j).1) hd (fun j => (hE j).2) μ k
  have hB := sum_incidence_batch_masses types fresh old batch hZero rfl hT' (fun _ => rfl) hd hDisj μ k
  have hCard : (seen k).card ≤ (old k).card := by
    rw [show seen k = paletteExposedEdges T (old k) from rfl,
      ← card_image_of_injOn (RainbowOn.exposed_colour_injective T (old k) label hLabel),
      paletteExposedEdges_colours]
    exact card_batchOldColours_le T hT _ _
  have hMass : ∑ i ∈ types k, μ i ≤ 1 := by
    rw [← hTotal]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hμ i)
  unfold paletteJointMass
  rw [sum_add_distrib]
  refine (congrArg₂ (· + ·) hA hB).le.trans ?_
  rw [← add_mul]
  exact (mul_le_mul_of_nonneg_left hMass (by positivity)).trans (by
    rw [mul_one,two_mul]
    exact add_le_add (by exact_mod_cast hCard) le_rfl)

end HarmoniousTrees.Compact
