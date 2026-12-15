module

public import HarmoniousTrees.Compact.DensePathPreliminary
public import HarmoniousTrees.Compact.DensePathCounts
public import HarmoniousTrees.Compact.DenseStarOutcome

@[expose] public section

/-! The star assignment leaves a feasible stage schedule up to a bounded number of individual repairs. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

open PathDraw

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {r : V} {M : ℕ} {L : TreeLayers T r M} {region marks : Finset V}
  {n : ℕ} [NeZero n] {b : ℝ} {d : ZMod n → PathCoin} {old : V → ZMod n}
  {P : StagePools n b} {U W : Finset (ZMod n)}

set_option maxHeartbeats 850000 in
theorem path_front_cost (F : Front L region marks false) (D : PathPools P d U W)
    (hm : marks ⊆ region) (hN : region.card + 6*marks.card ≤ n)
    (hC : L.core.card ≤ denseSlack n b) (hSize : Sizes d marks.card (denseSlack n b))
    (hCost : (L.stars region marks).card ≤ F.stars.card + 5*denseSlack n b)
    (hDemand : U.card ≤ F.stars.card + 6*denseSlack n b) (hEq : W.card=U.card) :
    F.losses P ≤ 30*denseSlack n b := by
  let e := denseSlack n b
  have hM : (∑ i, taggedDemand markTag F.demand true i) - P.marked.card ≤ e := by
    have h : (∑ i, taggedDemand markTag F.demand true i) ≤ marks.card := F.marked_demand
    rw [D.marked]
    have := hSize.many
    omega
  have hR : (∑ i, taggedDemand markTag F.demand false i) - P.ordinary.card ≤ 11*e := by
    rw [D.ordinary]
    have := F.ordinary_demand
    have := F.waiting_unmarked hm
    have := space_bound (labels d) U
    have := hSize.rows
    omega
  have hZ : (∑ i, F.demand i) - P.incoming.card ≤ 8*e := by
    rw [D.incoming,F.demand_sum]
    have hg : F.eligible.card ≤ F.waiting.card := card_le_card sdiff_subset
    have hh := F.waiting_card
    rw [F.start_card] at hh
    have := space_bound (colours d) W
    have := hSize.cols
    omega
  have hU : F.waiting.card - F.eligible.card ≤ 6*e := by
    have h := F.missed
    simp only [Bool.false_eq_true,↓reduceIte] at h
    omega
  unfold Front.losses StagePools.deficit
  omega

set_option maxRecDepth 3000 in
theorem start_paths (hC : L.core.card ≤ denseSlack n b)
    (hm : marks ⊆ region) (hN : region.card + 6*marks.card ≤ n)
    (hSize : Sizes d marks.card (denseSlack n b))
    (hF : FourierBound (starts d) (2*(n:ℝ)^(1/2+b)))
    (out : StarOutcome T (L.small region) (L.stars region marks) old (labels d) (colours d) b) :
    ∃ (F : Front L region marks false) (P : StagePools n b), PathPools P d out.R out.Z ∧
      DensePartial T F.start out.label ∧
      DenseStarFootprint T (L.small region) F.start old out.label out.R out.Z ∧
      F.losses P ≤ 30*denseSlack n b := by
  obtain ⟨P,D⟩ := PathPools.make out.rows out.cols hF out.rowBound out.colBound
  let F : Front L region marks false :=
    ⟨out.filled,∅,out.sub,empty_subset _,fun _ => rfl,by simp⟩
  have hs : F.start = L.small region ∪ out.filled := union_empty _
  have hSmall : (L.small region).card ≤ denseSlack n b := (card_le_card inter_subset_right).trans hC
  have hStar : (L.stars region marks).card ≤ F.stars.card + 5*denseSlack n b := by
    change _ ≤ out.filled.card + _
    have := out.cost
    omega
  have hDem : out.R.card ≤ F.stars.card + 6*denseSlack n b := by have := out.demand; omega
  exact ⟨F,P,D,hs.symm ▸ out.partialRows,hs.symm ▸ out.footprint,
    path_front_cost F D hm hN hC hSize hStar hDem out.equal⟩

end

end HarmoniousTrees.CompactDense
