module

public import HarmoniousTrees.Compact.DensePathPools

@[expose] public section

/-! Cost and alignment of the preliminary path labelling after all matching stages. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

open PathDraw

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {S R : ℕ → Finset V} {n N q : ℕ} [NeZero n] {b p : ℝ} {d : ZMod n → PathCoin}
  {P : StagePools n b} {U W : Finset (ZMod n)} {tag : Fin N → Bool}

namespace PathPools

variable (D : PathPools P d U W)

include D

theorem initial_expense (hT : T.IsAcyclic) {small A : Finset V} {old f : V → ZMod n}
    (h : DenseStarFootprint T small A old f U W) :
    expense d T A f ≤ 2*small.card := by
  have hY : Disjoint U (Y d) := D.rows.mono_right subset_union_right
  have hCost := expense_mono h.labels h.colours hY D.cols
  refine hCost.trans ?_
  rw [expense,two_mul]
  exact Nat.add_le_add ((card_le_card inter_subset_left).trans card_image_le)
    ((card_le_card inter_subset_left).trans (denseUsedColours_card T hT small old))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
theorem execute (hn : 6 < n) (hd : repairs p d) (hT : T.IsAcyclic)
    (f : V → ZMod n) (hF : DensePartial T (S 0) f)
    (B : ∀ i < N, PathBatch T (S i) (R i) (S (i+1)) (slot tag i) n)
    (A : StageSupply T P S R tag q) (small : Finset V) (old : V → ZMod n)
    (hStar : DenseStarFootprint T small (S 0) old f U W)
    (hRoom : ((6*(14*small.card+6*q):ℕ):ℝ) ≤ (n:ℝ)*pathMenuProbability p/2) :
    ∃ g, DensePartial T (S N) g ∧ (∀ w ∈ S 0, g w=f w) ∧
      (∀ i (hi : i < N), (B i hi).aligned (R i) g ∧
        (slot tag i = true → ∀ v ∈ R i, g v ∈ starts d ∪ Y d)) ∧
      expense d T (S N) g ≤ 14*small.card+6*q := by
  let X := fun i => laneSupport (slot tag i) (A.X i)
  have hX (i) (hi : i < N) : A.X i ⊆ P.labels (slot tag i) := by
    rw [slot,dite_eq_left hi]
    exact A.labels i hi
  have hSep (i j) (h : i < j) (hj : j < N) : Disjoint (X i) (X j) :=
    D.expanded_disjoint (hX _ (h.trans hj)) (hX j hj) (A.separateX _ _ h hj)
  let L : LaneSequence T S R N d A.X A.Y (slot tag) A.short :=
    ⟨B,A.stage,fun i hi x hx y hy => D.apart (hX i hi hx) (hX i hi hy),
      fun i hi => (D.reserve (hX i hi)).1,
      fun i hi => (D.incoming_free (A.colours i hi)).1,hSep,A.separateY⟩
  let loss := denseStageLoss T (S 0) f X A.Y A.short
  have hTotal : (∑ i ∈ range N, loss i) ≤ (∑ i ∈ range N, A.short i) + 2*small.card :=
    hStar.loss hT X A.Y A.short N (fun i hi => (D.reserve (hX i hi)).2)
      (fun i hi => (D.incoming_free (A.colours i hi)).2) hSep A.separateY
  have hSpend : expense d T (S 0) f + 6*(∑ i ∈ range N, loss i) ≤ 14*small.card+6*q := by
    have := D.initial_expense hT hStar
    have := A.missed
    omega
  obtain ⟨g,hG,hOld,hDone,hCost⟩ := L.run hn hd f hF
    ((Nat.cast_le.mpr (Nat.mul_le_mul_left 6 hSpend)).trans hRoom)
  refine ⟨g,hG,hOld,fun i hi => ⟨(hDone i hi).1,?_⟩,hCost.trans hSpend⟩
  intro he v hv
  rcases mem_union.mp ((hDone i hi).2 v hv) with h|h
  · have h' := hX i hi h
    rw [he] at h'
    exact mem_union_left _ (D.hit h')
  · exact mem_union_right _ h

end PathPools

end

end HarmoniousTrees.CompactDense
