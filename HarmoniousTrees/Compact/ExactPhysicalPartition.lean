module

public import HarmoniousTrees.Compact.ExactLibraryPartition
public import HarmoniousTrees.Compact.ExactBlockAssembly

@[expose] public section

/-! Lift the symbolic reserve partitions to actual tagged vertices. -/

open Finset
open scoped Classical

namespace HarmoniousTrees.CompactDense

open DenseExact HallPaige

noncomputable section

variable {n b : ℕ} [NeZero n] {R : Triple (ZMod n)}

def ReserveRelationLibrary.allBlocks (L : ReserveRelationLibrary R) (b : ℕ) : Finset (L.BlockIndex b) :=
  (L.tokens b).image Sum.inl ∪ (((L.occurrences b) ×ˢ (L.occurrences b)).filter (fun pq =>
    (occurrenceTerm L.label L.coordinate pq.1).1 = (occurrenceTerm L.label L.coordinate pq.2).1)).image Sum.inr

def ReserveRelationLibrary.inputPiece (L : ReserveRelationLibrary R) (b : ℕ)
    (j : L.BlockIndex b) (i : Fin 3) : Finset (ZMod n) :=
  (R i).filter (fun x => ∃ v : taggedVertices R, v.val = (i,x) ∧ j = Sum.inl (L.inputToken b v))

def ReserveRelationLibrary.physicalBlock (L : ReserveRelationLibrary R) (b : ℕ)
    (pieces : L.Occurrence b × Bool → Triple (ZMod n)) (j : L.BlockIndex b) (i : Fin 3) : Finset (ZMod n) :=
  tripleUnion ((L.auxiliaryBlock b j) ∩ (L.occurrences b ×ˢ univ)) pieces i ∪ L.inputPiece b j i

theorem ReserveRelationLibrary.physicalBlock_subset (L : ReserveRelationLibrary R) (b : ℕ)
    (pieces : L.Occurrence b × Bool → Triple (ZMod n)) (j : L.BlockIndex b) (i : Fin 3) :
    L.physicalBlock b pieces j i ⊆ tripleUnion (L.occurrences b ×ˢ univ) pieces i ∪ R i := by
  intro x hx
  rcases mem_union.mp hx with hAux | hInput
  · obtain ⟨u,hu,hx⟩ := mem_biUnion.mp hAux
    exact mem_union_left _ (mem_biUnion.mpr ⟨u,(mem_inter.mp hu).2,hx⟩)
  · exact mem_union_right _ ((mem_filter.mp hInput).1)

theorem partitioned_reserve_physical_blocks (R : Triple (ZMod n)) (hR : 0 < (taggedVertices R).card)
    {b : ℕ} (hb : n < 2^b) :
    ∃ L : ReserveRelationLibrary R, ∀ (pieces : L.Occurrence b × Bool → Triple (ZMod n)),
      (∀ i, Set.PairwiseDisjoint (↑(L.occurrences b ×ˢ (univ : Finset Bool)) : Set (L.Occurrence b × Bool))
        (fun u => pieces u i)) →
      (∀ i, Disjoint (tripleUnion (L.occurrences b ×ˢ univ) pieces i) (R i)) →
      ∀ S : Triple (ZMod n), BalancedZero S → (∀ i, S i ⊆ R i) →
        ∃ chosen ⊆ L.allBlocks b,
          (∀ i, Set.PairwiseDisjoint (chosen : Set (L.BlockIndex b)) (fun j => L.physicalBlock b pieces j i)) ∧
          tripleUnion chosen (L.physicalBlock b pieces) =
            (fun i => tripleUnion (L.occurrences b ×ˢ univ) pieces i ∪ S i) := by
  classical
  obtain ⟨L,hL⟩ := exists_partitioning_reserve_library R hR hb
  refine ⟨L,fun pieces hDisj hAway S hS hSub => ?_⟩
  obtain ⟨chosen,hRows,hPairs,hInputs,hAuxDisj,hAuxCover⟩ := hL S hS hSub
  let copies := L.occurrences b ×ˢ (univ : Finset Bool)
  have hChosen : chosen ⊆ L.allBlocks b := by
    intro j hj
    cases j with
    | inl t => exact mem_union_left _ (mem_image_of_mem _ (hRows t hj))
    | inr pq =>
      obtain ⟨p,q⟩ := pq
      obtain ⟨hp,hq,hs⟩ := hPairs p q hj
      exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,hs⟩))
  have hInputsInS (j : L.BlockIndex b) (hj : j ∈ chosen) (i : Fin 3) {x : ZMod n}
      (hx : x ∈ L.inputPiece b j i) : x ∈ S i := by
    obtain ⟨_,v,hv,rfl⟩ := mem_filter.mp hx
    have hS' := (hInputs v).mp hj
    rw [hv,mem_taggedVertices] at hS'
    exact hS'
  refine ⟨chosen,hChosen,fun i j hj l hl hne => ?_,?_⟩
  · apply disjoint_left.mpr
    intro x hx hx'
    rcases mem_union.mp hx with h1 | h1 <;> rcases mem_union.mp hx' with h2 | h2
    · obtain ⟨u,hu,hx⟩ := mem_biUnion.mp h1
      obtain ⟨v,hv,hx'⟩ := mem_biUnion.mp h2
      have hE : u = v := by
        by_contra hUV
        exact disjoint_left.mp (hDisj i (mem_inter.mp hu).2 (mem_inter.mp hv).2 hUV) hx hx'
      subst v
      exact disjoint_left.mp (hAuxDisj hj hl hne) (mem_inter.mp hu).1 (mem_inter.mp hv).1
    · obtain ⟨u,hu,hx⟩ := mem_biUnion.mp h1
      exact disjoint_left.mp (hAway i) (mem_biUnion.mpr ⟨u,(mem_inter.mp hu).2,hx⟩) (mem_filter.mp h2).1
    · obtain ⟨u,hu,hx⟩ := mem_biUnion.mp h2
      exact disjoint_left.mp (hAway i) (mem_biUnion.mpr ⟨u,(mem_inter.mp hu).2,hx⟩) (mem_filter.mp h1).1
    · obtain ⟨_,v,hv,he⟩ := mem_filter.mp h1
      obtain ⟨_,w,hw,he'⟩ := mem_filter.mp h2
      have hV : v = w := Subtype.ext (hv.trans hw.symm)
      exact hne (he.trans (hV ▸ he').symm)
  · funext i
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
      rcases mem_union.mp hx with h | h
      · obtain ⟨u,hu,hx⟩ := mem_biUnion.mp h
        exact mem_union_left _ (mem_biUnion.mpr ⟨u,(mem_inter.mp hu).2,hx⟩)
      · exact mem_union_right _ (hInputsInS j hj i h)
    · intro hx
      rcases mem_union.mp hx with h | h
      · obtain ⟨u,hu,hx⟩ := mem_biUnion.mp h
        have hu' : u ∈ chosen.biUnion (L.auxiliaryBlock b) := hAuxCover ▸ hu
        obtain ⟨j,hj,hU⟩ := mem_biUnion.mp hu'
        exact mem_biUnion.mpr ⟨j,hj,mem_union_left _ (mem_biUnion.mpr ⟨u,mem_inter.mpr ⟨hU,hu⟩,hx⟩)⟩
      · let v : taggedVertices R := ⟨(i,x),(mem_taggedVertices _ _ _).mpr (hSub i h)⟩
        let j : L.BlockIndex b := Sum.inl (L.inputToken b v)
        have hj : j ∈ chosen := (hInputs v).mpr ((mem_taggedVertices _ _ _).mpr h)
        exact mem_biUnion.mpr ⟨j,hj,mem_union_right _ (mem_filter.mpr ⟨hSub i h,v,rfl,rfl⟩)⟩

end

end HarmoniousTrees.CompactDense
