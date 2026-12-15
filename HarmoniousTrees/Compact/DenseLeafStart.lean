module

public import HarmoniousTrees.Compact.DenseStarOutcome
public import HarmoniousTrees.Compact.DenseLeafPools

@[expose] public section

/-! Initial leaf placement for either common or dispersed marks. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {r : V} {M : ℕ} {L : TreeLayers T r M} {region marks : Finset V}
  {n : ℕ} [NeZero n] {b : ℝ} {c : Bool} {draw : ZMod n → Fin 3} {old : V → ZMod n}

structure LeafStart (L : TreeLayers T r M) (region marks : Finset V)
    (b : ℝ) (c : Bool) (draw : ZMod n → Fin 3) (old : V → ZMod n) where
  F : Front L region marks c
  label : V → ZMod n
  R : Finset (ZMod n)
  Z : Finset (ZMod n)
  P : LeafPools b c draw R Z
  cost : (L.stars region marks).card ≤ F.stars.card + 5*denseSlack n b
  demand : R.card ≤ F.stars.card + 6*denseSlack n b
  equal : Z.card = R.card
  marked : c = true → marks.card ≤ F.placed.card + 5*denseSlack n b
  partialRows : DensePartial T F.start label
  zero : label r = 0
  footprint : DenseStarFootprint T (L.small region) F.start old label
    (R ∪ leafExtra c draw) (Z ∪ leafExtra c draw)
  good : ∀ v ∈ F.placed, draw (label v) = 1

theorem LeafStart.missed (W : LeafStart L region marks b c draw old) :
    (missedLeafMarks marks W.label draw ∩ W.F.start).card ≤ L.core.card := by
  apply card_le_card
  intro v hv
  obtain ⟨hm,hv⟩ := mem_inter.mp hv
  obtain ⟨h,hb⟩ := mem_filter.mp hm
  rcases mem_union.mp hv with h'|h'
  · rcases mem_union.mp h' with hc|hs
    · exact (mem_inter.mp hc).2
    · exact (disjoint_left.mp W.F.stars_unmarked hs h).elim
  · exact (hb (W.good _ h')).elim

set_option maxHeartbeats 950000 in
theorem make_leaf_start (hTree : T.IsAcyclic) (hr : r ∈ region) (hm : marks ⊆ region)
    (hC : L.core.card ≤ denseSlack n b) (h0 : old r = 0)
    (hA : c = true → ∀ v ∈ marks, T.Adj r v)
    (hSize : marks.card ≤ (leafModel draw 0).card + denseSlack n b)
    (hF : FourierBound (leafModel draw 0) (2*(n:ℝ)^(1/2+b)))
    (W : StarOutcome T (L.small region) (L.stars region marks) old
      (leafReservedLabels draw) (leafReservedColours c draw) b) :
    Nonempty (LeafStart L region marks b c draw old) := by
  obtain ⟨P⟩ := leaf_pools W.R W.Z W.rows W.cols hF W.rowBound W.colBound
  have hSmall : (L.small region).card ≤ denseSlack n b := (card_le_card inter_subset_right).trans hC
  have hc : (L.stars region marks).card ≤ W.filled.card + 5*denseSlack n b := by
    have := W.cost
    omega
  have hd : W.R.card ≤ W.filled.card + 6*denseSlack n b := by have := W.demand; omega
  have hRoot : W.label r = 0 := (W.old _ (L.small_mem _ hr)).trans h0
  by_cases hf : c = false
  · let F : Front L region marks c := ⟨W.filled,∅,W.sub,empty_subset _,fun _ => rfl,hA⟩
    have hs : F.start = L.small region ∪ W.filled := union_empty _
    refine ⟨⟨F,W.label,W.R,W.Z,P,hc,hd,W.equal,fun h => (by simp [hf] at h),
      ?_,hRoot,?_,by simp [F]⟩⟩
    · rw [hs]
      exact W.partialRows
    · rw [hs,show leafExtra c draw = ∅ by simp [leafExtra,hf],union_empty,union_empty]
      exact W.footprint
  · have ht : c = true := Bool.eq_true_of_not_eq_false hf
    let Y := leafModel draw 0
    have hY : leafExtra c draw = Y := by simp [leafExtra,ht,Y]
    have hYR : Disjoint Y W.R := Disjoint.mono_left subset_union_left W.rows.symm
    have hYZ : Disjoint Y W.Z := by
      apply Disjoint.mono_left _ W.cols.symm
      simp [leafReservedColours,ht,Y]
    obtain ⟨A⟩ := L.common_field region marks hr (hA ht) W.filled W.sub
    obtain ⟨B,g,hB,hCount,hG,hKeep,hFoot,hLab⟩ := A.realise_common hTree old W.label W.R W.Z Y
      W.partialRows W.footprint hRoot hYR hYZ
    let F : Front L region marks c := ⟨W.filled,B,W.sub,hB,fun h => (by simp [ht] at h),hA⟩
    refine ⟨⟨F,g,W.R,W.Z,P,hc,hd,W.equal,?_,hG,?_,?_,?_⟩⟩
    · intro _
      have hu : (L.common region marks).card ≤ marks.card := card_le_card (filter_subset _ _)
      have ha := L.common_count region marks hm
      change marks.card ≤ B.card + _
      change marks.card ≤ Y.card + _ at hSize
      omega
    · exact (hKeep _ (mem_union_left _ (L.small_mem _ hr))).trans hRoot
    · rw [hY]
      exact hFoot
    · intro v hv
      simpa [Y,leafModel,sampledSet] using hLab v hv

end

end HarmoniousTrees.CompactDense
