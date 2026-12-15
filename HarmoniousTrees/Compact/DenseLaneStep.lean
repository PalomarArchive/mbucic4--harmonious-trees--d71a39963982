module

public import HarmoniousTrees.Compact.DensePathLanes

@[expose] public section

/-! Insert one representative and its isolated translates, preserving the colours at all earlier vertices. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {S R A : Finset V} {n : ℕ} [NeZero n] {c : Bool}

namespace PathBatch

variable (B : PathBatch T S R A c n)

set_option maxHeartbeats 700000 in
theorem place (J : Finset V) (hJ : J ⊆ R) (v) (hv : v ∈ R) (hn : v ∉ J)
    (f : V → ZMod n) (hF : DensePartial T (B.filled J) f) (x : ZMod n)
    (hL : Disjoint (laneLabels c x) ((B.filled J).image f))
    (hC : Disjoint (laneIncoming T S f v x) (denseUsedColours T (B.filled J) f)) :
    ∃ g : V → ZMod n, DensePartial T (B.filled (insert v J)) g ∧
      (∀ w ∈ B.filled J, g w = f w) ∧ (∀ w ∈ B.group v, g w = x+B.offset w) ∧
      (B.filled (insert v J)).image g ⊆ (B.filled J).image f ∪ laneLabels c x ∧
      denseUsedColours T (B.filled (insert v J)) g ⊆ denseUsedColours T (B.filled J) f ∪ laneIncoming T S f v x := by
  let U := B.filled J
  let W := B.filled (insert v J)
  let a := Function.update f v x
  let g (w) := if w ∈ B.group v then x+B.offset w else f w
  have hD := B.available hJ hv hn
  have hV := B.member v hv
  have hv' : v ∉ U := disjoint_left.mp hD hV
  have hSub : W ⊆ A := B.within (insert_subset hv hJ)
  have hMem (w) (hw : w ∈ W) : w ∈ B.group v ∨ w ∈ U :=
    mem_union.mp (show w ∈ B.group v ∪ U by rw [← B.next]; exact hw)
  have hNew (w) (hw : w ∈ B.group v) : g w=x+B.offset w := ite_eq_left hw
  have hOld (w) (hw : w ∈ U) : g w=f w := ite_eq_right (fun he => disjoint_left.mp hD he hw)
  have hRow (w) (hw : w ∈ B.group v) : g w ∈ laneLabels c x :=
    mem_image.mpr ⟨B.offset w,(B.steps v hv) ▸ mem_image_of_mem _ hw,(hNew _ hw).symm⟩
  have hSep (w) (hw : w ∈ B.group v) (y) (hy : y ∈ U) : g w ≠ g y := fun he =>
    disjoint_left.mp hL (hRow w hw) (mem_image.mpr ⟨y,hy,(hOld _ hy).symm.trans he.symm⟩)
  have hInj : Set.InjOn g (W : Set V) := by
    intro w hw y hy he
    rcases hMem w hw with hw|hw <;> rcases hMem y hy with hy|hy
    · rw [hNew _ hw,hNew _ hy] at he
      exact B.injective _ hv hw hy (add_left_cancel he)
    · exact (hSep _ hw _ hy he).elim
    · exact (hSep _ hy _ hw he.symm).elim
    · rw [hOld _ hw,hOld _ hy] at he
      exact hF.1 hw hy he
  have hEarly (w) (hw : w ∈ U) (ha : T.Adj v w) : w ∈ S :=
    (B.edges _ hv _ hV w (B.within hJ hw) ha).2
  have hCol (w) (hw : w ∈ U) (ha : T.Adj v w) : x+f w ∈ laneIncoming T S f v x :=
    mem_image_of_mem _ (mem_inter.mpr ⟨hEarly w hw ha,(T.mem_neighborFinset _ _).mpr ha⟩)
  obtain ⟨hPart,_,hUsed⟩ := dense_vertex_extension T U f hF v hv' x
    (disjoint_left.mp hL (laneLabels_mem _ _)) (fun w hw ha => disjoint_left.mp hC (hCol w hw ha))
  have hAt (w) (hw : w ∈ W) (y) (hy : y ∈ W) (ha : T.Adj w y) :
      w ∈ insert v U ∧ g w = a w := by
    rcases hMem _ hw with hw|hw
    · obtain ⟨rfl,_⟩ := B.edges _ hv _ hw _ (hSub hy) ha
      exact ⟨mem_insert_self _ _,by rw [hNew _ hw,B.origin _ hv,add_zero]; simp [a]⟩
    · refine ⟨mem_insert_of_mem hw,(hOld _ hw).trans ?_⟩
      have he : w ≠ v := fun he => hv' (he ▸ hw)
      simp [a,he]
  have hEdge (e) (he : e ∈ denseUsedEdges T W) :
      e ∈ denseUsedEdges T (insert v U) ∧ edgeSum g e = edgeSum a e := by
    induction e using Sym2.inductionOn with
    | _ w y =>
      obtain ⟨ha,hw,hy⟩ := (denseUsedEdges_mk T W w y).mp he
      obtain ⟨hw',he⟩ := hAt w hw y hy ha
      obtain ⟨hy',he'⟩ := hAt y hy w hw ha.symm
      exact ⟨(denseUsedEdges_mk _ _ _ _).mpr ⟨ha,hw',hy'⟩,by rw [edgeSum_mk,he,he',edgeSum_mk]⟩
  refine ⟨g,⟨hInj,?_⟩,hOld,hNew,?_,?_⟩
  · intro e he e' he' h
    exact hPart.2 (hEdge _ he).1 (hEdge _ he').1 ((hEdge _ he).2.symm.trans (h.trans (hEdge _ he').2))
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    rcases hMem w hw with hw|hw
    · exact mem_union_right _ (hRow w hw)
    · exact mem_union_left _ (mem_image.mpr ⟨w,hw,(hOld _ hw).symm⟩)
  · intro z hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    have hm : edgeSum g e ∈ denseUsedColours T (insert v U) a :=
      mem_image.mpr ⟨e,(hEdge _ he).1,(hEdge _ he).2.symm⟩
    rw [show a = Function.update f v x from rfl,hUsed] at hm
    rcases mem_union.mp hm with hm|hm
    · exact mem_union_left _ hm
    obtain ⟨w,hw,he'⟩ := mem_image.mp hm
    rw [← he']
    exact mem_union_right _ (hCol w (mem_inter.mp hw).1 ((T.mem_neighborFinset _ _).mp (mem_inter.mp hw).2))

end PathBatch

end

end HarmoniousTrees.CompactDense
