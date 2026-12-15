module

public import HarmoniousTrees.Compact.ExactLibrarySize
public import HarmoniousTrees.Compact.ExactPhysicalPartition
public import HarmoniousTrees.Compact.ExactPackPieces

@[expose] public section

/-! Count the candidate blocks and bound the new vertices required per block. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

open DenseExact HallPaige

noncomputable section

variable {n b : ℕ} [NeZero n] {R : Triple (ZMod n)}

theorem ReserveRelationLibrary.tokens_card_le (L : ReserveRelationLibrary R) (b : ℕ) :
    (L.tokens b).card ≤ 16*(2^L.d*(2+b+L.d*(2+b))) := by
  have hSub : L.tokens b ⊆ (univ : Finset (ExactRelationRow L.d b (Fin 2))).sigma (fun _ => univ) :=
    fun t _ => mem_sigma.mpr ⟨mem_univ _,mem_univ _⟩
  refine (card_le_card hSub).trans ((row_tokens_card_bound _).trans_eq ?_)
  rw [card_univ,card_exactRelationRow,Fintype.card_fin]

theorem ReserveRelationLibrary.allBlocks_card_le (L : ReserveRelationLibrary R) (b : ℕ) :
    (L.allBlocks b).card ≤ (L.tokens b).card +
      (L.occurrences b).card*(2*(b+3)*(16*((2+b)*(1+2*L.d)))) := by
  let O := L.occurrences b
  let symbol (o : L.Occurrence b) := (occurrenceTerm L.label L.coordinate o).1
  let P := (O ×ˢ O).filter (fun pq => symbol pq.1=symbol pq.2)
  have hPair : P ⊆ O.biUnion (fun p => (O.filter (fun q => symbol q=symbol p)).image (fun q => (p,q))) := by
    intro pq hp
    obtain ⟨hq,he⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := mem_product.mp hq
    exact mem_biUnion.mpr ⟨pq.1,h1,mem_image_of_mem _ (mem_filter.mpr ⟨h2,he.symm⟩)⟩
  have hCount : P.card ≤ O.card*(2*(b+3)*(16*((2+b)*(1+2*L.d)))) := by
    refine (card_le_card hPair).trans (card_biUnion_le.trans ?_)
    refine (sum_le_sum (fun p (_ : p ∈ O) => card_image_le.trans (L.symbol_fibre_card_le b (symbol p)))).trans_eq ?_
    simp only [sum_const]
    rfl
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le (card_image_le.trans hCount))

theorem ReserveRelationLibrary.auxiliaryBlock_card_le (L : ReserveRelationLibrary R) (b : ℕ)
    (j : L.BlockIndex b) : (L.auxiliaryBlock b j).card ≤ 2*(b+3) := by
  cases j with
  | inl t =>
    let T := (L.occurrences b).filter (fun o => o.1=t)
    let U := (univ : Finset (Fin (exactTokenTerms L.label L.coordinate t).length))
    let o (i : Fin (exactTokenTerms L.label L.coordinate t).length) : L.Occurrence b := ⟨t,i⟩
    have hSub : T ⊆ U.image o := by
      rintro ⟨row,i⟩ ho
      have ht : row=t := (mem_filter.mp ho).2
      subst row
      exact mem_image_of_mem _ (mem_univ _)
    refine card_image_le.trans ((card_le_card hSub).trans (card_image_le.trans ?_))
    rw [card_univ,Fintype.card_fin]
    exact exactTokenTerms_length_le L.label L.coordinate L.coordinate_bound t
  | inr pq =>
    obtain ⟨p,q⟩ := pq
    refine (card_insert_le _ _).trans ?_
    rw [card_singleton]
    omega

theorem ReserveRelationLibrary.inputPiece_card_le (L : ReserveRelationLibrary R) (b : ℕ)
    (j : L.BlockIndex b) (i : Fin 3) : (L.inputPiece b j i).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨_,v,hv,he⟩ := mem_filter.mp hx
  obtain ⟨_,w,hw,he'⟩ := mem_filter.mp hy
  have hV := L.inputToken_injective b (Sum.inl.inj (he.symm.trans he'))
  exact congrArg Prod.snd (hv.symm.trans ((congrArg Subtype.val hV).trans hw))

theorem tripleUnion_size_le_sum {I G : Type*} [DecidableEq I] [DecidableEq G]
    (S : Finset I) (pieces : I → Triple G) : tripleSize (tripleUnion S pieces) ≤ ∑ j ∈ S, tripleSize (pieces j) := by
  unfold tripleSize
  rw [sum_comm]
  exact sum_le_sum (fun i _ => card_biUnion_le)

theorem ReserveRelationLibrary.physicalBlock_size_le (L : ReserveRelationLibrary R) (b : ℕ)
    (pieces : L.Occurrence b × Bool → Triple (ZMod n))
    (hSmall : ∀ u ∈ L.occurrences b ×ˢ (univ : Finset Bool), tripleSize (pieces u) ≤ 8)
    (j : L.BlockIndex b) : tripleSize (L.physicalBlock b pieces j) ≤ 16*(b+3)+3 := by
  let belong := L.auxiliaryBlock b j ∩ (L.occurrences b ×ˢ (univ : Finset Bool))
  have hFew : belong.card ≤ 2*(b+3) :=
    (card_le_card (inter_subset_left)).trans (L.auxiliaryBlock_card_le b j)
  have hAdded : tripleSize (tripleUnion belong pieces) ≤ 16*(b+3) := by
    refine (tripleUnion_size_le_sum belong pieces).trans
      ((sum_le_sum (fun u hu => hSmall u (mem_inter.mp hu).2)).trans ?_)
    rw [sum_const]
    change belong.card*8 ≤ _
    exact (Nat.mul_le_mul_right 8 hFew).trans_eq (by ring)
  have hInput : tripleSize (L.inputPiece b j) ≤ 3 := by
    unfold tripleSize
    rw [Fin.sum_univ_three]
    have h0 := L.inputPiece_card_le b j 0
    have h1 := L.inputPiece_card_le b j 1
    have h2 := L.inputPiece_card_le b j 2
    omega
  refine LE.le.trans ?_ (Nat.add_le_add hAdded hInput)
  change (∑ i, ((tripleUnion belong pieces i) ∪ L.inputPiece b j i).card) ≤ _
  rw [tripleSize,tripleSize,← sum_add_distrib]
  exact sum_le_sum (fun i _ => card_union_le _ _)

end

end HarmoniousTrees.CompactDense
