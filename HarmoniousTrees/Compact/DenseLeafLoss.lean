module

public import HarmoniousTrees.Compact.DenseLeafStart

@[expose] public section

/-! Total cost in the leaf construction, with the extra reserved colours charged only for common marks. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {r : V} {M : ℕ} {L : TreeLayers T r M} {region marks : Finset V}
  {n : ℕ} [NeZero n] {b : ℝ} {c : Bool} {draw : ZMod n → Fin 3} {old : V → ZMod n}

set_option maxHeartbeats 850000 in
theorem LeafStart.cost_bound (W : LeafStart L region marks b c draw old)
    (hm : marks ⊆ region) (hN : region.card + marks.card ≤ n)
    (hC : L.core.card ≤ denseSlack n b)
    (hSize : marks.card ≤ (leafModel draw 0).card + denseSlack n b)
    (hBig : ∀ i, (leafModel draw i).card ≤ marks.card + denseSlack n b) :
    W.F.losses W.P.pools ≤ 40*denseSlack n b := by
  let e := denseSlack n b
  let X := ∑ i, taggedDemand markTag W.F.demand true i
  let V₀ := ∑ i, taggedDemand markTag W.F.demand false i
  have hMark : X - W.P.pools.marked.card ≤ e := by
    have h : X ≤ if c then 0 else marks.card := W.F.marked_demand
    by_cases hc : c = true
    · rw [ite_eq_left hc] at h
      omega
    · rw [ite_eq_right hc] at h
      rw [W.P.mark hc]
      omega
  have hRows : V₀ - W.P.pools.ordinary.card ≤ 8*e := by
    have hV : V₀ ≤ (W.F.waiting \ marks).card := W.F.ordinary_demand
    have := W.F.waiting_unmarked hm
    have := W.P.rowSpace
    have hR : (leafReservedLabels draw).card ≤ 2*(marks.card+e) :=
      (card_union_le _ _).trans (by rw [two_mul]; exact Nat.add_le_add (hBig _) (hBig _))
    have := W.demand
    omega
  have hCols : (∑ i, W.F.demand i) - W.P.pools.incoming.card ≤ 13*e := by
    rw [W.F.demand_sum]
    have hg : W.F.eligible.card ≤ W.F.waiting.card := card_le_card sdiff_subset
    have hh := W.F.waiting_card
    rw [W.F.start_card] at hh
    have := W.demand
    have := W.equal
    have hZ := W.P.colSpace
    by_cases hc : c = true
    · have hu : (leafReservedColours c draw).card ≤ 2*(marks.card+e) := by
        rw [leafReservedColours,ite_eq_left hc,two_mul]
        exact (card_union_le _ _).trans (Nat.add_le_add (hBig _) (hBig _))
      have := W.marked hc
      omega
    · rw [leafReservedColours,ite_eq_right hc] at hZ
      have := hBig 2
      omega
  have hMissing : W.F.waiting.card - W.F.eligible.card ≤ 11*e := by
    have h := W.F.missed
    have := W.cost
    split at h
    · rename_i hc
      have := W.marked hc
      omega
    · omega
  unfold Front.losses StagePools.deficit
  change _ + (X - _ + (V₀ - _) + _) + _ ≤ _
  omega

theorem LeafStart.budget (W : LeafStart L region marks b c draw old)
    (q leaves : ℕ) (hq : q ≤ 40*denseSlack n b) (hC : L.core.card ≤ denseSlack n b)
    (hL : leaves ≤ denseSlack n b) (hPos : 0 < denseSlack n b) :
    (missedLeafMarks marks W.label draw ∩ W.F.start).card +
      8*(L.small region).card+5+3*q+2*leaves ≤ 150*denseSlack n b := by
  have := W.missed
  have hs : (L.small region).card ≤ L.core.card := card_le_card inter_subset_right
  omega

end

end HarmoniousTrees.CompactDense
