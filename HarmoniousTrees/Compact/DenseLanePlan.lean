module

public import HarmoniousTrees.Compact.DenseLaneStep

@[expose] public section

/-! Realise compatible block assignments simultaneously over the old partial labelling. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {S R A D : Finset V} {n : ℕ} [NeZero n] {c : Bool} {f : V → ZMod n}

theorem laneIncoming_congr {f g : V → ZMod n} (T : SimpleGraph V) [DecidableRel T.Adj]
    (h : ∀ w ∈ S, g w=f w) (v) (x : ZMod n) :
    laneIncoming T S g v x = laneIncoming T S f v x :=
  image_congr (fun w hw => congrArg (x+·) (h w (mem_inter.mp hw).1))

structure LanePlan (T : SimpleGraph V) [DecidableRel T.Adj] (S D : Finset V) (c : Bool)
    (f val : V → ZMod n) : Prop where
  rows : ∀ v ∈ D, Disjoint (laneLabels c (val v)) (S.image f)
  cols : ∀ v ∈ D, Disjoint (laneIncoming T S f v (val v)) (denseUsedColours T S f)
  rowSep : ∀ v ∈ D, ∀ w ∈ D, v ≠ w → Disjoint (laneLabels c (val v)) (laneLabels c (val w))
  colSep : ∀ v ∈ D, ∀ w ∈ D, v ≠ w →
    Disjoint (laneIncoming T S f v (val v)) (laneIncoming T S f w (val w))

namespace PathBatch

variable (B : PathBatch T S R A c n)

set_option maxHeartbeats 700000 in
theorem planned (hF : DensePartial T S f) (hD : D ⊆ R)
    (val : V → ZMod n) (P : LanePlan T S D c f val) (J : Finset V) (hJ : J ⊆ D) :
    ∃ g, DensePartial T (B.filled J) g ∧ (∀ w ∈ S, g w=f w) ∧
      B.aligned J g ∧ (∀ v ∈ J, g v = val v) ∧
      (B.filled J).image g ⊆ S.image f ∪ J.biUnion (fun v => laneLabels c (val v)) ∧
      denseUsedColours T (B.filled J) g ⊆ denseUsedColours T S f ∪
        J.biUnion (fun v => laneIncoming T S f v (val v)) := by
  induction J using Finset.induction_on with
  | empty =>
    rw [B.initial]
    exact ⟨f,hF,fun _ _ => rfl,by simp [aligned],by simp,subset_union_left,subset_union_left⟩
  | @insert v J hn ih =>
    obtain ⟨hv,hSub⟩ := insert_subset_iff.mp hJ
    have hJR := hSub.trans hD
    obtain ⟨g,hPart,hKeep,hAl,hAt,hRows,hCols⟩ := ih hSub
    have hL : Disjoint (laneLabels c (val v)) ((B.filled J).image g) := by
      apply Disjoint.mono_right hRows
      refine disjoint_union_right.mpr ⟨P.rows v hv,disjoint_left.mpr ?_⟩
      intro z hz hz'
      obtain ⟨w,hw,hz'⟩ := mem_biUnion.mp hz'
      exact disjoint_left.mp (P.rowSep v hv w (hSub hw) (fun e => hn (e.symm ▸ hw))) hz hz'
    have hC : Disjoint (laneIncoming T S g v (val v)) (denseUsedColours T (B.filled J) g) := by
      rw [laneIncoming_congr T hKeep]
      apply Disjoint.mono_right hCols
      refine disjoint_union_right.mpr ⟨P.cols v hv,disjoint_left.mpr ?_⟩
      intro z hz hz'
      obtain ⟨w,hw,hz'⟩ := mem_biUnion.mp hz'
      exact disjoint_left.mp (P.colSep v hv w (hSub hw) (fun e => hn (e.symm ▸ hw))) hz hz'
    obtain ⟨u,hU,hOld,hNew,hX,hY⟩ := B.place J hJR v (hD hv) hn g hPart (val v) hL hC
    rw [laneIncoming_congr T hKeep] at hY
    refine ⟨u,hU,fun w hw => (hOld w (B.initial_sub _ hw)).trans (hKeep w hw),
      B.aligned_next hJR (hD hv) hOld hNew hAl,?_,?_,?_⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl|hw
      · rw [hNew _ (B.member _ (hD hv)),B.origin _ (hD hv),add_zero]
      exact (hOld w (B.sub hJR hw)).trans (hAt w hw)
    · rw [biUnion_insert,← union_assoc,union_right_comm]
      exact hX.trans (union_subset_union hRows (Subset.refl _))
    · rw [biUnion_insert,← union_assoc,union_right_comm]
      exact hY.trans (union_subset_union hCols (Subset.refl _))

end PathBatch

end

end HarmoniousTrees.CompactDense
