module

public import HarmoniousTrees.Compact.DenseLeafStages

@[expose] public section

/-! Turn Fourier blocks and the degree bound on the actual parents into
matching supplies, including undersized and partially funded batches. -/

open Finset Filter
open scoped Classical BigOperators ZMod

namespace HarmoniousTrees.CompactDense

noncomputable section

def denseStageShortfall (n demand s : ℕ) (δ : ℝ) : ℕ :=
  demand - s + if (n : ℝ)/(denseDegreeCutoff n δ : ℝ)^2 ≤ s then
    ⌊(s : ℝ)*(n : ℝ)^(-δ)⌋₊ else s

variable {V : Type*} [Fintype V] [DecidableEq V] {n s r : ℕ} [NeZero n]

theorem dense_parent_multiplicity (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset V)
    (f : V → ZMod n) (hPart : DensePartial T S f) (batch : Fin s ↪ V) (parent : Fin s → S)
    (hAdj : ∀ i, T.Adj (batch i) (parent i).val)
    (hDegree : ∀ i, T.degree (parent i).val ≤ r) (x : ZMod n) :
    multiplicity (fun i => f (parent i)) x ≤ r := by
  let A := univ.filter (fun i => f (parent i) = x)
  change A.card ≤ r
  rcases A.eq_empty_or_nonempty with h | ⟨i,hi⟩
  · simp [h]
  have hSub : A.image batch ⊆ T.neighborFinset (parent i).val := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have he : (parent j).val = (parent i).val := hPart.1 (parent j).property (parent i).property
      ((mem_filter.mp hj).2.trans (mem_filter.mp hi).2.symm)
    rw [← he]
    exact (T.mem_neighborFinset _ _).mpr (hAdj j).symm
  rw [← card_image_of_injective _ batch.injective]
  exact (card_le_card hSub).trans ((T.card_neighborFinset_eq_degree _).le.trans (hDegree i))

set_option maxHeartbeats 550000 in
theorem eventually_dense_leaf_stage {δ : ℝ} (hδ : 0 < δ) (hδUpper : δ ≤ 1/100) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n], ∀ (T : SimpleGraph V) [_adj : DecidableRel T.Adj]
      (S R eligible : Finset V) (labels colours : Finset (ZMod n)) (r s : ℕ),
    Disjoint R S → (∀ v ∈ R, ∀ w ∈ R, ¬T.Adj v w) →
    (∀ v ∈ R, (S ∩ T.neighborFinset v).card ≤ 2) →
    eligible ⊆ R → (∀ v ∈ eligible, ∃ u : S, T.Adj v u.val ∧
      (∀ w ∈ S, T.Adj v w → w = u.val) ∧ T.degree u.val ≤ r) →
    s ≤ eligible.card → labels.card = s → colours.card = s →
    1 ≤ r → (r : ℝ) ≤ (n : ℝ)^(1-50*δ) →
    (∀ k ≠ 0, ‖𝓕 (fun x => (indicator labels x : ℂ)) k‖ ≤ (n : ℝ)^(1/2+δ)) →
    (∀ k ≠ 0, ‖𝓕 (fun x => (indicator colours x : ℂ)) k‖ ≤ (n : ℝ)^(1/2+δ)) →
    DenseLeafStage T S R labels colours (denseStageShortfall n R.card s δ) := by
  filter_upwards [eventually_denseApprox hδ hδUpper] with n hApprox
  intro inst T adj S R eligible labels colours r s hFresh hInd hEarlier hSub hEligible hs hL hC hr hR hFL hFC
  refine ⟨hFresh,hInd,hEarlier,fun f hPart => ?_⟩
  obtain ⟨A,hA,hCard⟩ := exists_subset_card_eq hs
  let e : Fin s ≃ A := Fintype.equivOfCardEq (by simp [hCard])
  let batch : Fin s ↪ V := e.toEmbedding.trans (Function.Embedding.subtype fun v => v ∈ A)
  have hIn (i) : batch i ∈ eligible := hA (e i).property
  choose parent hParent hOnly hDegree using (fun i => hEligible _ (hIn i))
  let shifts (i) := f (parent i)
  have hMult := dense_parent_multiplicity T S f hPart batch parent hParent hDegree
  by_cases hSize : (n : ℝ)/(denseDegreeCutoff n δ : ℝ)^2 ≤ s
  · obtain ⟨P,hMatch,hMiss⟩ := hApprox shifts labels colours hL hC hSize hr hR hMult hFL hFC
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
