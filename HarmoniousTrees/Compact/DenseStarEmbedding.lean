module

public import HarmoniousTrees.Compact.DensePartialInduce
public import HarmoniousTrees.Compact.DenseBatchExtension

@[expose] public section

/-! Place all retained star assignments in the graph with their translated colours. -/

open Finset
open scoped Classical

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] {n : ℕ} [NeZero n]

theorem embed_dense_star_positions (T : SimpleGraph V) [DecidableRel T.Adj]
    (S : Finset V) (f : V → ZMod n) (hPart : DensePartial T S f)
    (parent : I → S) (stars : I → Finset V) (positions : I → Finset (ZMod n))
    (hStars : ∀ i j, i ≠ j → Disjoint (stars i) (stars j))
    (hPositions : ∀ i j, i ≠ j → Disjoint (positions i) (positions j))
    (hOutside : ∀ i v, v ∈ stars i → v ∉ S) (hParent : ∀ i v, v ∈ stars i → T.Adj v (parent i).val)
    (hOnly : ∀ i v, v ∈ stars i → ∀ w, (w ∈ S ∨ ∃ j, w ∈ stars j) → T.Adj v w → w=(parent i).val)
    (hPlan : ∀ i, (positions i).card ≤ (stars i).card) (π : ZMod n ≃ ZMod n)
    (hLayout : ∀ i x, x ∈ positions i → π x=x+f (parent i))
    (hLabel : ∀ i x, x ∈ positions i → x ∉ S.image f)
    (hColour : ∀ i x, x ∈ positions i → π x ∉ denseUsedColours T S f) :
    ∃ (filled : I → Finset V) (row : ∀ i, filled i ≃ positions i) (g : V → ZMod n),
      (∀ i, filled i ⊆ stars i) ∧ DensePartial T (S ∪ univ.biUnion filled) g ∧
      (∀ v ∈ S, g v=f v) ∧ ∀ i v, g v.val=(row i v).val := by
  classical
  have hChoose (i : I) : ∃ filled : Finset V, filled ⊆ stars i ∧ filled.card=(positions i).card :=
    exists_subset_card_eq (hPlan i)
  choose filled hSub hCard using hChoose
  let row (i : I) : filled i ≃ positions i := Fintype.equivOfCardEq
    (by simp only [Fintype.card_coe]; exact hCard i)
  let X := Σ i, filled i
  have hOwner {x y : X} (h : x.2.val=y.2.val) : x.1=y.1 := by
    by_contra hne
    have hy : x.2.val ∈ stars y.1 := by rw [h]; exact hSub _ y.2.property
    exact disjoint_left.mp (hStars _ _ hne) (hSub _ x.2.property) hy
  let chosen : X ↪ V := ⟨fun x => x.2.val,fun ⟨i,v⟩ ⟨j,w⟩ h => by
    have he : i=j := hOwner (x := ⟨i,v⟩) (y := ⟨j,w⟩) h
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext h)⟩
  let values (x : X) : ZMod n := (row x.1 x.2).val
  have hInt (x : X) : values x ∈ positions x.1 := (row x.1 x.2).property
  have hVal : Function.Injective values := by
    rintro ⟨i,v⟩ ⟨j,w⟩ h
    have he : i=j := by
      by_contra hne
      have hIn : (row i v).val ∈ positions j := by rw [show (row i v).val=(row j w).val from h]; exact (row j w).property
      exact disjoint_left.mp (hPositions i j hne) (row i v).property hIn
    subst j
    exact congrArg (Sigma.mk i) ((row i).injective (Subtype.ext h))
  let old (v : (S : Set V)) := f v.val
  obtain ⟨hL,hC⟩ := (dense_partial_iff_induced T S f).mp hPart
  have hShift (x : X) : values x+old (parent x.1)=π (values x) := (hLayout x.1 _ (hInt x)).symm
  obtain ⟨extEdges,hEdge⟩ := dense_used_edge_equiv T S
  have hOldColour (a : (T.induce (S : Set V)).edgeSet) : edgeSum old a.val ∈ denseUsedColours T S f := by
    refine mem_image.mpr ⟨(extEdges a).val,(extEdges a).property,?_⟩
    rw [hEdge]
    exact (edgeSum_comp Subtype.val f a.val).symm
  have hOnly' (i : X) (w : V) (hw : w ∈ (S : Set V) ∪ Set.range chosen) (ha : T.Adj (chosen i) w) :
      w=(parent i.1).val := by
    apply hOnly _ _ (hSub i.1 i.2.property) _ _ ha
    rcases hw with hw | ⟨j,rfl⟩
    · exact Or.inl hw
    · exact Or.inr ⟨j.1,hSub j.1 j.2.property⟩
  obtain ⟨q,hQ,hDistinct,hOld,hFill,_⟩ := extend_dense_successful_batch (G := T) (S : Set V) old hL hC
    chosen (fun x => parent x.1) values (fun x => hOutside _ _ (hSub x.1 x.2.property))
    (fun x => hParent _ _ (hSub x.1 x.2.property)) hOnly' hVal
    (fun x => fun ⟨v,h⟩ => hLabel _ _ (hInt x) (mem_image.mpr ⟨v.val,v.property,h⟩))
    (fun x y hh => hVal (π.injective ((hShift x).symm.trans (hh.trans (hShift y)))))
    (fun x a h => hColour _ _ (hInt x) (by rw [← hShift x, h]; exact hOldColour a))
  let joined := (S : Set V) ∪ Set.range chosen
  let g (v : V) := if h : v ∈ joined then q ⟨v,h⟩ else f v
  have hG (v : joined) : g v.val=q v := by simp [g,v.property]
  have hSet : ((S ∪ univ.biUnion filled : Finset V) : Set V) = joined := by
    ext w
    simp only [coe_union,Set.mem_union,mem_coe,mem_biUnion,mem_univ,true_and,joined,Set.mem_range]
    refine or_congr Iff.rfl ⟨?_,?_⟩
    · rintro ⟨i,hi⟩
      exact ⟨⟨i,⟨w,hi⟩⟩,rfl⟩
    · rintro ⟨⟨i,v⟩,rfl⟩
      exact ⟨i,v.property⟩
  refine ⟨filled,row,g,hSub,?_,fun v hv => (hG ⟨v,Or.inl hv⟩).trans (hOld ⟨v,hv⟩),fun i v => ?_⟩
  · apply (dense_partial_iff_induced T _ g).mpr
    rw [hSet]
    simp_rw [hG]
    exact ⟨hQ,hDistinct⟩
  · exact (hG ⟨v.val,Or.inr ⟨⟨i,v⟩,rfl⟩⟩).trans (hFill ⟨i,v⟩)

end

end HarmoniousTrees.CompactDense
