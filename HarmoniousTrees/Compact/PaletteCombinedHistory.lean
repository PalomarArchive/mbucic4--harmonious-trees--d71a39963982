module

public import HarmoniousTrees.Compact.PaletteCombinedScore

@[expose] public section

/-! From a single history bound to the two directed deletion estimates on the core. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact RankedAffine

private theorem palette_history_add {A : Type*} (p q : ∀ j, (Fin j → A) → A → ℝ)
    (k : ℕ) (history : Fin k → A) :
    historyScore p k history + historyScore q k history =
      historyScore (fun j h a => p j h a + q j h a) k history := by
  induction k with
  | zero => simp [historyScore]
  | succ k ih =>
    simp only [historyScore]
    rw [← ih]
    ring

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {n : ℕ} [NeZero n]

theorem palette_joint_core_history (T : SimpleGraph V) [DecidableRel T.Adj]
    (initial : V → ZMod n) (batch : ℕ → Finset V) (slot : ∀ j, batch j ↪ Fin 4) (d : ℕ → ZMod n)
    (parent : I → V) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (S : Finset (ZMod n))
    (hDisj : ∀ j, Disjoint (stageVertices ∅ batch j) (batch j))
    (hInd : ∀ j, ∀ a ∈ batch j, ∀ b ∈ batch j, ¬ T.Adj a b)
    (k : ℕ) (history : Fin k → ZMod n × ZMod n × ZMod n)
    (hParent : ∀ i, parent i ∈ stageVertices ∅ batch k) :
    let old := stageVertices ∅ batch
    let label := paletteScheduleLabel initial batch slot d
    let f := label k history
    let total := historyScore (fun j h p => paletteJointIncrement T (old j) (batch j) parent μ S
      (extendQuartet (batch j) (slot j) (label j h) (d j) p)) k history
    (∀ R : Finset (ZMod n), (old k).image f ⊆ R →
      (∑ x ∈ S, if x ∈ R then 0 else
        shiftAverage (f ∘ parent) μ (fun y => if y ∈ batchOldColours T (old k) f then 1 else 0) x) ≤ total) ∧
      (∑ y ∈ S, shiftAverage (fun i => -f (parent i)) μ
        (fun x => if x ∈ (old k).image f then 1 else 0) y) ≤ total := by
  classical
  intro old label f total
  have hAll : paletteTypesAt parent (old k) = univ := by
    ext i
    simp [paletteTypesAt, old, hParent]
  have hJoint : paletteIncidenceScore univ (paletteExposedEdges T (old k)) μ (rowPaletteTest f parent S) +
      paletteIncidenceScore univ (old k) μ (columnPaletteTest f parent S) = total := by
    rw [← hAll]
    exact (congrArg₂ (· + ·)
      (palette_row_score_eq_history T initial batch slot d parent μ S hDisj hInd k history)
      (palette_column_score_eq_history initial batch slot d parent μ S hDisj k history)).trans
      (palette_history_add _ _ k history)
  rw [← hJoint]
  exact ⟨fun R hR => (palette_core_row_incidence_le T (old k) f parent μ hμ S R hR).trans
      (le_add_of_nonneg_right (paletteIncidenceScore_nonnegative _ _ μ hμ _)),
    (palette_core_column_incidence_le (old k) f parent μ hμ S).trans
      (le_add_of_nonneg_left (paletteIncidenceScore_nonnegative _ _ μ hμ _))⟩

end HarmoniousTrees.Compact
