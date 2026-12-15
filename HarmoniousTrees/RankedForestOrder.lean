module

public import HarmoniousTrees.RankedForest
public import HarmoniousTrees.RankedOrder

@[expose] public section

/-! A ranked order of the groups of a forest. -/

namespace HarmoniousTrees.RankedForest

variable {V W : Type*} [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq W]

theorem exists_group_order (hG : G.IsAcyclic) (group : V → W)
    (hFiber : ∀ w : W, Nat.card {v // group v = w} ≤ 2)
    (hIndependent : ∀ ⦃v w⦄, G.Adj v w → group v ≠ group w)
    (rank : W → ℕ) (hRankInj : Function.Injective rank) (hRankPos : ∀ w, 0 < rank w)
    (groups : Finset W) :
    ∃ order : List W, order.Nodup ∧ (∀ w, w ∈ order ↔ w ∈ groups) ∧
      ∀ w ∈ order, order.idxOf w + 1 ≤ 2 * rank w ∧
        RankedOrder.degree (leftGroup (G := G) group) (rightGroup (G := G) group)
          ((order.take (order.idxOf w + 1)).toFinset) w ≤ 8 :=
  RankedOrder.exists_ranked_order (leftGroup (G := G) group) (rightGroup (G := G) group)
    (left_ne_right hIndependent) rank hRankInj hRankPos
    (groupEdges_filter_card_lt hG group hFiber) groups

end HarmoniousTrees.RankedForest
