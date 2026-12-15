module

public import HarmoniousTrees.Compact.PaletteGraphIncidence
public import HarmoniousTrees.Compact.PaletteSchedule
public import HarmoniousTrees.Compact.PaletteEdgeObservations

@[expose] public section

/-! The incidence scores are the accumulated pair counts of the actual graph schedule. -/

namespace HarmoniousTrees.Compact

open Finset RankedAffine

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {n : ℕ} [NeZero n]

def paletteTypesAt (parent : I → V) (sites : Finset V) : Finset I :=
  univ.filter fun i => parent i ∈ sites

theorem paletteTypesAt_union (parent : I → V) (s t : Finset V) :
    paletteTypesAt parent (s ∪ t) = paletteTypesAt parent s ∪ paletteTypesAt parent t := by
  ext i
  simp [paletteTypesAt]

theorem paletteTypesAt_disjoint (parent : I → V) (s t : Finset V) (h : Disjoint s t) :
    Disjoint (paletteTypesAt parent s) (paletteTypesAt parent t) := by
  apply disjoint_left.mpr
  intro i hi ht
  exact disjoint_left.mp h (mem_filter.mp hi).2 (mem_filter.mp ht).2

theorem paletteTypesAt_card_le (parent : I ↪ V) (sites : Finset V) :
    (paletteTypesAt parent sites).card ≤ sites.card := by
  rw [← card_image_of_injective _ parent.injective]
  exact card_le_card (fun _ h => by obtain ⟨i, hi, rfl⟩ := mem_image.mp h; exact (mem_filter.mp hi).2)

noncomputable def paletteIncidenceIncrement {E : Type*} (types fresh : Finset I)
    (observations added : Finset E) (weight : I → ℝ) (test : I → E → Prop) : ℝ :=
  paletteIncidenceScore types added weight test +
    paletteIncidenceScore fresh observations weight test + paletteIncidenceScore fresh added weight test

theorem paletteIncidenceIncrement_nonneg {E : Type*} [DecidableEq E] (types fresh : Finset I)
    (observations added : Finset E) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (test : I → E → Prop) :
    0 ≤ paletteIncidenceIncrement types fresh observations added μ test := by
  unfold paletteIncidenceIncrement
  exact add_nonneg (add_nonneg (paletteIncidenceScore_nonnegative types added μ hμ test)
    (paletteIncidenceScore_nonnegative fresh observations μ hμ test))
    (paletteIncidenceScore_nonnegative fresh added μ hμ test)

noncomputable def paletteIncidenceBatchMass {E : Type*} (types fresh : Finset I)
    (observations added : Finset E) (μ : I → ℝ) : ℝ :=
  (added.card : ℝ) * (∑ i ∈ types, μ i) + (observations.card : ℝ) * (∑ i ∈ fresh, μ i) +
    (added.card : ℝ) * ∑ i ∈ fresh, μ i

theorem paletteIncidenceBatchMass_nonneg {E : Type*} (types fresh : Finset I)
    (observations added : Finset E) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) :
    0 ≤ paletteIncidenceBatchMass types fresh observations added μ := by
  unfold paletteIncidenceBatchMass
  exact add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun i _ => hμ i))
    (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun i _ => hμ i)))
    (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun i _ => hμ i))

theorem palette_row_score_eq_history (T : SimpleGraph V) [DecidableRel T.Adj]
    (initial : V → ZMod n) (batch : ℕ → Finset V) (slot : ∀ j, batch j ↪ Fin 4) (d : ℕ → ZMod n)
    (parent : I → V) (μ : I → ℝ) (S : Finset (ZMod n))
    (hDisj : ∀ j, Disjoint (stageVertices ∅ batch j) (batch j))
    (hInd : ∀ j, ∀ a ∈ batch j, ∀ b ∈ batch j, ¬ T.Adj a b)
    (k : ℕ) (history : Fin k → ZMod n × ZMod n × ZMod n) :
    let old := stageVertices ∅ batch
    let label := paletteScheduleLabel initial batch slot d
    let added (j : ℕ) := (univ : Finset (BatchEdges T (old j) (batch j))).image (paletteBatchEdge T (old j) (batch j))
    paletteIncidenceScore (paletteTypesAt parent (old k)) (paletteExposedEdges T (old k)) μ
      (rowPaletteTest (label k history) parent S) =
      historyScore (fun j hist p => paletteIncidenceIncrement (paletteTypesAt parent (old j))
        (paletteTypesAt parent (batch j)) (paletteExposedEdges T (old j)) (added j) μ
        (rowPaletteTest (extendQuartet (batch j) (slot j) (label j hist) (d j) p) parent S)) k history := by
  classical
  intro old label added
  apply paletteIncidenceScore_eq_history (fun j => paletteTypesAt parent (old j))
    (fun j => paletteExposedEdges T (old j)) (fun j => paletteTypesAt parent (batch j)) added
    (weight := μ) (test := fun j hist => rowPaletteTest (label j hist) parent S)
    (extendTest := fun j hist p =>
      rowPaletteTest (extendQuartet (batch j) (slot j) (label j hist) (d j) p) parent S)
    (k := k) (history := history)
  · exact Or.inl (by simp [old, stageVertices, paletteTypesAt])
  · exact fun j => paletteTypesAt_union parent (old j) (batch j)
  · exact fun j => (paletteExposedEdges_union T (old j) (batch j) (hDisj j) (hInd j)).1
  · exact fun j => paletteTypesAt_disjoint parent (old j) (batch j) (hDisj j)
  · exact fun j => (paletteExposedEdges_union T (old j) (batch j) (hDisj j) (hInd j)).2
  · intro j hist i hi e he
    have hParent : parent i ∈ old j := (mem_filter.mp hi).2
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨_, ha, hb⟩ := (mem_paletteExposedEdges T (old j) a b).mp he
      have same (x : V) (hx : x ∈ old j) : label (j + 1) hist x = label j (Fin.init hist) x :=
        paletteScheduleLabel_prefix_stable initial ∅ batch slot d (fun j _ => hDisj j)
          hist (Nat.le_succ j) hx
      simp only [rowPaletteTest, edgeSum_mk, same _ ha, same _ hb, same _ hParent]
  · intro j hist
    rfl

theorem palette_column_score_eq_history (initial : V → ZMod n) (batch : ℕ → Finset V)
    (slot : ∀ j, batch j ↪ Fin 4) (d : ℕ → ZMod n) (parent : I → V) (μ : I → ℝ)
    (S : Finset (ZMod n)) (hDisj : ∀ j, Disjoint (stageVertices ∅ batch j) (batch j))
    (k : ℕ) (history : Fin k → ZMod n × ZMod n × ZMod n) :
    let old := stageVertices ∅ batch
    let label := paletteScheduleLabel initial batch slot d
    paletteIncidenceScore (paletteTypesAt parent (old k)) (old k) μ (columnPaletteTest (label k history) parent S) =
      historyScore (fun j hist p => paletteIncidenceIncrement (paletteTypesAt parent (old j))
        (paletteTypesAt parent (batch j)) (old j) (batch j) μ
        (columnPaletteTest (extendQuartet (batch j) (slot j) (label j hist) (d j) p) parent S)) k history := by
  classical
  intro old label
  apply paletteIncidenceScore_eq_history (fun j => paletteTypesAt parent (old j)) old
    (fun j => paletteTypesAt parent (batch j)) batch
    (weight := μ) (test := fun j hist => columnPaletteTest (label j hist) parent S)
    (extendTest := fun j hist p =>
      columnPaletteTest (extendQuartet (batch j) (slot j) (label j hist) (d j) p) parent S)
    (k := k) (history := history)
  · exact Or.inr rfl
  · exact fun j => paletteTypesAt_union parent (old j) (batch j)
  · exact fun _ => rfl
  · exact fun j => paletteTypesAt_disjoint parent (old j) (batch j) (hDisj j)
  · exact hDisj
  · intro j hist i hi x hx
    have hParent : parent i ∈ old j := (mem_filter.mp hi).2
    have same (y : V) (hy : y ∈ old j) : label (j + 1) hist y = label j (Fin.init hist) y :=
      paletteScheduleLabel_prefix_stable initial ∅ batch slot d (fun j _ => hDisj j)
        hist (Nat.le_succ j) hy
    simp only [columnPaletteTest, same _ hx, same _ hParent]
  · intro j hist
    rfl

end HarmoniousTrees.Compact
