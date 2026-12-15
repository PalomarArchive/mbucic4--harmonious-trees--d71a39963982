module

public import HarmoniousTrees.Compact.DenseStagePlan

@[expose] public section

/-! It suffices to bound the number of eligible children of one parent, even at a high-degree vertex. -/

open Finset Filter
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n s r : ℕ} [NeZero n] {b : ℝ}

theorem eligible_multiplicity (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset V)
    (f : V → ZMod n) (hPart : DensePartial T S f) (batch : Fin s ↪ V) (parent : Fin s → S)
    (hAdj : ∀ i, T.Adj (batch i) (parent i).val)
    (eligible : Finset V) (hIn : ∀ i, batch i ∈ eligible)
    (hDegree : ∀ i, (eligible.filter (T.Adj (parent i).val)).card ≤ r) (x : ZMod n) :
    multiplicity (fun i => f (parent i)) x ≤ r := by
  let A := univ.filter (fun i => f (parent i) = x)
  change A.card ≤ r
  rcases A.eq_empty_or_nonempty with h | ⟨i,hi⟩
  · simp [h]
  have hSub : A.image batch ⊆ eligible.filter (T.Adj (parent i).val) := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have he : (parent j).val = (parent i).val := hPart.1 (parent j).property (parent i).property
      ((mem_filter.mp hj).2.trans (mem_filter.mp hi).2.symm)
    rw [← he]
    exact mem_filter.mpr ⟨hIn _,(hAdj j).symm⟩
  rw [← card_image_of_injective _ batch.injective]
  exact (card_le_card hSub).trans (hDegree i)

structure BatchGeometry (T : SimpleGraph V) [DecidableRel T.Adj]
    (S R eligible : Finset V) (r : ℕ) : Prop where
  fresh : Disjoint R S
  independent : ∀ v ∈ R, ∀ w ∈ R, ¬T.Adj v w
  earlier : ∀ v ∈ R, (S ∩ T.neighborFinset v).card ≤ 2
  subset : eligible ⊆ R
  single : ∀ v ∈ eligible, ∃ u : S, T.Adj v u.val ∧
    (∀ w ∈ S, T.Adj v w → w = u.val) ∧ (eligible.filter (T.Adj u.val)).card ≤ r

set_option maxHeartbeats 500000 in
theorem BatchGeometry.stage {T : SimpleGraph V} [DecidableRel T.Adj]
    {S R eligible : Finset V} (g : BatchGeometry T S R eligible r)
    (h : StageBounds n b) (labels colours : Finset (ZMod n))
    (hs : s ≤ eligible.card) (hL : labels.card = s) (hC : colours.card = s)
    (hr : 1 ≤ r) (hR : (r : ℝ) ≤ (n : ℝ)^(1-50*(100*b)))
    (hFL : FourierBound labels ((n:ℝ)^(1/2+100*b))) (hFC : FourierBound colours ((n:ℝ)^(1/2+100*b))) :
    DenseLeafStage T S R labels colours (denseStageShortfall n R.card s (100*b)) := by
  obtain ⟨hFresh,hInd,hEarlier,hSub,hEligible⟩ := g
  refine ⟨hFresh,hInd,hEarlier,fun f hPart => ?_⟩
  obtain ⟨A,hA,hCard⟩ := exists_subset_card_eq hs
  let e : Fin s ≃ A := Fintype.equivOfCardEq (by simp [hCard])
  let batch : Fin s ↪ V := e.toEmbedding.trans (Function.Embedding.subtype fun v => v ∈ A)
  have hIn (i) : batch i ∈ eligible := hA (e i).property
  choose parent hParent hOnly hDegree using (fun i => hEligible _ (hIn i))
  let shifts (i) := f (parent i)
  have hMult := eligible_multiplicity T S f hPart batch parent hParent eligible hIn hDegree
  by_cases hSize : (n : ℝ)/(denseDegreeCutoff n (100*b) : ℝ)^2 ≤ s
  · obtain ⟨P,hMatch,hMiss⟩ := h.matchPairs shifts labels colours hL hC hSize hr hR hMult hFL hFC
    refine ⟨s,batch,parent,P,fun i => hSub (hIn i),hParent,hOnly,hMatch,?_⟩
    rw [denseStageShortfall,ite_eq_left hSize]
    have hFloor := Nat.le_floor hMiss
    omega
  · have hEmpty : PairMatching shifts labels colours ∅ :=
      ⟨empty_subset _,by simp [Set.InjOn],by simp [Set.InjOn],by simp [Set.InjOn]⟩
    refine ⟨s,batch,parent,∅,fun i => hSub (hIn i),hParent,hOnly,hEmpty,?_⟩
    rw [denseStageShortfall,ite_eq_right hSize]
    omega

end

end HarmoniousTrees.CompactDense
