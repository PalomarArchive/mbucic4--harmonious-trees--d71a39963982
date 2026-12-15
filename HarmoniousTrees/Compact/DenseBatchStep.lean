module

public import HarmoniousTrees.Compact.DensePartialInduce
public import HarmoniousTrees.Compact.DenseBatchMatching

@[expose] public section

/-! Insert the successful part of one ordinary matching into the finite forest state. -/

open Finset
open scoped Classical

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n s : ℕ} [NeZero n]

theorem extend_dense_partial_batch (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset V)
    (f : V → ZMod n) (hPart : DensePartial T S f) (batch : Fin s ↪ V)
    (parent : Fin s → S) (hNew : ∀ i, batch i ∉ S) (hParent : ∀ i, T.Adj (batch i) (parent i).val)
    (hOnly : ∀ i w, w ∈ (S : Set V) ∪ Set.range batch → T.Adj (batch i) w → w=(parent i).val)
    (labels colours : Finset (ZMod n)) (P : Finset (Fin s × ZMod n))
    (hMatch : PairMatching (fun i => f (parent i)) labels colours P) :
    let usedLabels := S.image f
    let usedColours := denseUsedColours T S f
    let good := cleanDenseMatching (fun i => f (parent i)) P usedLabels usedColours
    let selected := (univ : Finset good).image (fun q => batch q.val.1)
    ∃ g : V → ZMod n, DensePartial T (S ∪ selected) g ∧ (∀ w ∈ S, g w=f w) ∧
      (∀ q : good, g (batch q.val.1)=q.val.2) ∧
      (∀ w ∈ selected, g w ∈ labels) ∧
      denseUsedColours T (S ∪ selected) g ⊆ usedColours ∪ colours ∧
      P.card ≤ selected.card+(usedLabels ∩ labels).card+(usedColours ∩ colours).card := by
  intro usedLabels usedColours good selected
  let old (v : (S : Set V)) := f v.val
  obtain ⟨hInj,hDist⟩ := (dense_partial_iff_induced T S f).mp hPart
  obtain ⟨e,hE⟩ := dense_used_edge_equiv T S
  have hRows : Set.range old ⊆ (usedLabels : Set (ZMod n)) := by
    rintro _ ⟨v,rfl⟩
    exact mem_image_of_mem _ v.property
  have hColours (a : (T.induce (S : Set V)).edgeSet) : edgeSum old a.val ∈ usedColours := by
    refine mem_image.mpr ⟨(e a).val,(e a).property,?_⟩
    rw [hE]
    exact (edgeSum_comp Subtype.val f a.val).symm
  obtain ⟨q,hQ,hColour,hOld,hNewLab,_⟩ := extend_from_dense_batch_matching (G := T) (S : Set V) old hInj hDist
    batch (fun i => parent i) hNew hParent hOnly labels colours P hMatch usedLabels usedColours hRows hColours
  let joined := (S : Set V) ∪ Set.range (fun q : good => batch q.val.1)
  have hJoined : ((S ∪ selected : Finset V) : Set V)=joined := by
    ext v
    simp only [coe_union,Set.mem_union,mem_coe,joined,Set.mem_range,selected,mem_image,mem_univ,true_and]
  have hChoice : Function.Injective (fun q : good => batch q.val.1) := fun x y h => Subtype.ext
    (hMatch.occurrences (mem_filter.mp x.property).1 (mem_filter.mp y.property).1 (batch.injective h))
  have hCount : selected.card=good.card := by
    dsimp only [selected]
    rw [card_image_of_injective _ hChoice,card_univ,Fintype.card_coe]
  let g (v : V) := if h : v ∈ joined then q ⟨v,h⟩ else f v
  have hVal (w : joined) : g w.val=q w := by simp [g,w.property]
  have hFull : DensePartial T (S ∪ selected) g := by
    apply (dense_partial_iff_induced T (S ∪ selected) g).mpr
    rw [hJoined]
    simp_rw [hVal]
    exact ⟨hQ,hColour⟩
  have hExt (w : V) (hw : w ∈ S) : g w=f w :=
    (hVal ⟨w,Or.inl hw⟩).trans (hOld ⟨w,hw⟩)
  have hAssigned (w : good) : g (batch w.val.1)=w.val.2 :=
    (hVal ⟨batch w.val.1,Or.inr ⟨w,rfl⟩⟩).trans (hNewLab w)
  have hAvailable (w : good) : w.val.2 ∈ labels ∧ f (parent w.val.1)+w.val.2 ∈ colours :=
    mem_goodPairs.mp (hMatch.edges (mem_filter.mp w.property).1)
  refine ⟨g,hFull,hExt,hAssigned,?_,?_,?_⟩
  · intro w hw
    obtain ⟨p,_,rfl⟩ := mem_image.mp hw
    rw [hAssigned p]
    exact (hAvailable p).1
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    induction a using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨hAdj,hu,hv⟩ := (denseUsedEdges_mk T _ u v).mp ha
      have hUV (w : V) (hw : w ∈ S ∪ selected) : w ∈ (S : Set V) ∪ Set.range batch := by
        rcases mem_union.mp hw with h | h
        · exact Or.inl h
        · obtain ⟨p,_,rfl⟩ := mem_image.mp h
          exact Or.inr ⟨p.val.1,rfl⟩
      rcases mem_union.mp hu with hu' | hu'
      · rcases mem_union.mp hv with hv' | hv'
        · rw [edgeSum_mk,hExt u hu',hExt v hv']
          exact mem_union_left _ (mem_image.mpr ⟨s(u,v),(denseUsedEdges_mk T S u v).mpr ⟨hAdj,hu',hv'⟩,rfl⟩)
        · obtain ⟨p,_,rfl⟩ := mem_image.mp hv'
          have hParentEq := hOnly p.val.1 u (hUV u hu) hAdj.symm
          rw [edgeSum_mk,hAssigned p,hExt u hu',hParentEq]
          exact mem_union_right _ (hAvailable p).2
      · obtain ⟨p,_,rfl⟩ := mem_image.mp hu'
        have hParentEq := hOnly p.val.1 v (hUV v hv) hAdj
        rw [edgeSum_mk,hAssigned p,hParentEq,hExt _ (parent p.val.1).property,add_comm]
        exact mem_union_right _ (hAvailable p).2
  · rw [hCount]
    exact clean_dense_matching_intersect_card _ labels colours P hMatch usedLabels usedColours

end

end HarmoniousTrees.CompactDense
