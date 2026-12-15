module

public import HarmoniousTrees.Compact.DenseRunBatch
public import HarmoniousTrees.Compact.DensePathStart
public import HarmoniousTrees.Compact.DensePathBounds

@[expose] public section

/-! All expanded stages run on the original tree and leave just the two held leaves and the three gaps per path. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

open PathDraw

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {T : SimpleGraph V} [DecidableRel T.Adj] {r : V} {M n : ℕ}
  {L : TreeLayers T r M}

namespace CleanRuns

variable (P : CleanRuns L I) (H : HeldPair T)

variable [NeZero n] {d : ZMod n → PathCoin} {a b : ℝ}

structure Ready (P : CleanRuns L I) (H : HeldPair T) (d : ZMod n → PathCoin) (b : ℝ)
    (g : V → ZMod n) : Prop where
  labelled : DensePartial T (P.expand (P.region H)) g
  zero : g r = 0
  shift : ∀ i j, g (P.even i j) = g (P.head i) + j.val • (2:ZMod n)
  good : ∀ i, g (P.head i) ∈ starts d ∪ Y d
  cost : expense d T (P.expand (P.region H)) g ≤ 200*denseSlack n b

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4700 in
theorem execute (hT : T.IsTree) (hr : r ∈ skeletonVertices T) (hB : PathBounds n a b)
    (he : M = denseM n b) (hC : L.core.card ≤ denseSlack n b)
    (hd : repairs ((denseFinalSize n b:ℝ)/n) d)
    (F : Front L (P.region H) P.marks false) (pools : StagePools n b)
    {U W : Finset (ZMod n)} (D : PathPools pools d U W)
    (old f : V → ZMod n) (hF : DensePartial T F.start f) (hZero : f r=0)
    (hStar : DenseStarFootprint T (L.small (P.region H)) F.start old f U W)
    (hLoss : F.losses pools ≤ 30*denseSlack n b) :
    ∃ g, P.Ready H d b g := by
  have hM : 2 ≤ M := by rw [he]; exact hB.minDegree
  have hLow : (M:ℝ) ≤ (n:ℝ)^(1-50*(100*b)) := by rw [he]; exact hB.stage.low
  obtain ⟨A⟩ := (P.timeline H F hM hr).supply pools hB.stage he le_rfl hLow (fun _ => P.mark_bound hM)
  have hPart : DensePartial T (P.schedule H F 0) f := by rw [P.schedule_zero H F hM]; exact hF
  have hFoot : DenseStarFootprint T (L.small (P.region H)) (P.schedule H F 0) old f U W := by
    rw [P.schedule_zero H F hM]; exact hStar
  have hs : (L.small (P.region H)).card ≤ denseSlack n b := (card_le_card inter_subset_right).trans hC
  have hc : 14*(L.small (P.region H)).card+6*F.losses pools ≤ 200*denseSlack n b := by omega
  have hRoom : ((6*(14*(L.small (P.region H)).card+6*F.losses pools):ℕ):ℝ) ≤
      (n:ℝ)*pathMenuProbability ((denseFinalSize n b:ℝ)/n)/2 := by
    have h₀ := Nat.cast_le (α := ℝ) |>.mpr (Nat.mul_le_mul_left 6 hc)
    push_cast at h₀ ⊢
    linarith only [h₀,hB.menu,Nat.cast_nonneg (α := ℝ) (denseSlack n b)]
  obtain ⟨g,hG,hOld,hDone,hCost⟩ := D.execute hB.large hd hT.isAcyclic f hPart
    (P.make_batch H F hB.large hM) A _ old hFoot hRoom
  have hAssign := P.assigned H F hB.large hM g d hDone
  rw [P.schedule_last H F] at hG hCost
  have hr' : r ∈ P.schedule H F 0 := by
    rw [P.schedule_zero H F hM]
    exact F.root_mem (P.root_mem H hr)
  exact ⟨g,hG,(hOld _ hr').trans hZero,fun i => (hAssign i).1,fun i => (hAssign i).2,hCost.trans hc⟩

end CleanRuns

end

end HarmoniousTrees.CompactDense
