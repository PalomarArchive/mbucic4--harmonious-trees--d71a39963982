module

public import HarmoniousTrees.Compact.DenseEligibleStage

@[expose] public section

/-! A simultaneous choice of all blocks for an ordered list of batches. -/

open Finset Filter
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n N r : ℕ} [NeZero n] {b : ℝ}
  {T : SimpleGraph V} [DecidableRel T.Adj]

structure StageSupply (T : SimpleGraph V) [DecidableRel T.Adj] (P : StagePools n b)
    (S R : ℕ → Finset V) (tag : Fin N → Bool) (cost : ℕ) where
  X : ℕ → Finset (ZMod n)
  Y : ℕ → Finset (ZMod n)
  short : ℕ → ℕ
  stage : ∀ i < N, DenseLeafStage T (S i) (R i) (X i) (Y i) (short i)
  labels : ∀ i (hi : i < N), X i ⊆ P.labels (tag ⟨i,hi⟩)
  colours : ∀ i < N, Y i ⊆ P.incoming
  separateX : ∀ i j, i < j → j < N → Disjoint (X i) (X j)
  separateY : ∀ i j, i < j → j < N → Disjoint (Y i) (Y j)
  missed : (∑ i ∈ range N, short i) ≤ cost

set_option maxHeartbeats 700000 in
theorem StageBounds.supply (h : StageBounds n b) (P : StagePools n b)
    (S R : ℕ → Finset V) (tag : Fin N → Bool) (eligible : Fin N → Finset V)
    (hN : N ≤ 2*denseM n b) (hr : 1 ≤ r) (hR : (r : ℝ) ≤ (n : ℝ)^(1-50*(100*b)))
    (hGeom : ∀ i : Fin N, BatchGeometry T (S i) (R i) (eligible i) r) :
    let d := fun i => (eligible i).card
    Nonempty (StageSupply T P S R tag (((∑ i : Fin N, (R i).card) - (∑ i, d i)) +
      P.deficit tag d + 2*denseSlack n b)) := by
  intro d
  let count (i : Fin N) := (R i).card
  obtain ⟨A⟩ := P.blocks tag d h.parts (by rw [Fintype.card_fin]; exact hN.trans (Nat.mul_le_mul_left 2 h.small))
  have hStage (i : Fin N) : DenseLeafStage T (S i) (R i) (A.X i) (A.Y i) (A.loss count i) :=
    (hGeom i).stage h _ _ (A.le i) (A.labelCard i) (A.colourCard i) hr hR (A.labelFreq i) (A.colourFreq i)
  refine ⟨⟨slot A.X,slot A.Y,slot (A.loss count),?_,?_,?_,?_,?_,?_⟩⟩
  · intro i hi
    simpa only [slot,dite_eq_left hi] using hStage ⟨i,hi⟩
  · intro i hi
    simpa only [slot,dite_eq_left hi] using A.labelSub ⟨i,hi⟩
  · intro i hi
    simpa only [slot,dite_eq_left hi] using A.colourSub ⟨i,hi⟩
  · intro i j hij hj
    have hi := hij.trans hj
    simp only [slot,dite_eq_left hi,dite_eq_left hj]
    exact A.labelDisjoint _ _ (fun he => hij.ne (congrArg Fin.val he))
  · intro i j hij hj
    have hi := hij.trans hj
    simp only [slot,dite_eq_left hi,dite_eq_left hj]
    exact A.colourDisjoint _ _ (fun he => hij.ne (congrArg Fin.val he))
  · rw [sum_slot]
    exact A.total h hN count (fun i => card_le_card (hGeom i).subset)

end

end HarmoniousTrees.CompactDense
