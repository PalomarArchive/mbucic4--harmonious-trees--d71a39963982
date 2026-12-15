module

public import HarmoniousTrees.Compact.ExactAuxiliaryChargeSum
public import HarmoniousTrees.Compact.ExactChargeAssembly

@[expose] public section

/-! The pictured auxiliary sets make every selectable block balance exactly. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

open DenseExact HallPaige CubeTransfers

noncomputable section

variable {n b : ℕ} [NeZero n] {R : Triple (ZMod n)}

def ReserveRelationLibrary.copyCharge (L : ReserveRelationLibrary R) (u : L.Occurrence b × Bool) :
    Charge (ZMod n) := signedCharge u.2 (L.symbolCharge (occurrenceTerm L.label L.coordinate u.1).1)

private theorem auxiliaryBlock_subset_copies (L : ReserveRelationLibrary R)
    (j : L.BlockIndex b) (hj : j ∈ L.allBlocks b) :
    L.auxiliaryBlock b j ⊆ L.occurrences b ×ˢ (univ : Finset Bool) := by
  intro u hu
  obtain ⟨o,s⟩ := u
  cases j with
  | inl t =>
    obtain ⟨p,hp,he⟩ := mem_image.mp hu
    have hEq := congrArg Prod.fst he
    exact mem_product.mpr ⟨hEq ▸ (mem_filter.mp hp).1,mem_univ _⟩
  | inr pq =>
    obtain ⟨p,q⟩ := pq
    have hPair : (p,q) ∈ ((L.occurrences b) ×ˢ (L.occurrences b)).filter (fun z =>
        (occurrenceTerm L.label L.coordinate z.1).1 = (occurrenceTerm L.label L.coordinate z.2).1) := by
      rcases mem_union.mp hj with h | h
      · obtain ⟨_,_,he⟩ := mem_image.mp h
        cases he
      · obtain ⟨v,hv,he⟩ := mem_image.mp h
        rwa [← Sum.inr.inj he]
    obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp hPair).1
    change (o,s) ∈ ({(p,true),(q,false)} : Finset (L.Occurrence b × Bool)) at hu
    rcases mem_insert.mp hu with he | he
    · exact mem_product.mpr ⟨(congrArg Prod.fst he).symm ▸ hp,mem_univ _⟩
    · exact mem_product.mpr ⟨(congrArg Prod.fst (mem_singleton.mp he)).symm ▸ hq,mem_univ _⟩

private theorem row_input_piece_charge (L : ReserveRelationLibrary R) (t : ExactRowToken L.d b)
    (ht : t ∈ L.tokens b) :
    blockCharge (L.inputPiece b (.inl t)) = expandedToCharge (L.rowInputCharge t.1) := by
  cases ht₁ : t.1 with
  | inl x =>
    obtain ⟨⟨v,hv⟩,hSign⟩ := (mem_filter.mp ht).2 x ht₁
    have ht' : t = L.inputToken b v := L.eq_inputToken v t (ht₁.trans (congrArg Sum.inl hv.symm)) hSign
    have hPieces : L.inputPiece b (.inl t) = fun i => if i=v.val.1 then {v.val.2} else ∅ := by
      funext i
      ext y
      by_cases h : i=v.val.1
      · simp only [h,ite_true,mem_singleton]
        constructor
        · intro hy
          obtain ⟨_,w,hw,hw'⟩ := mem_filter.mp hy
          have hEq : v=w := L.inputToken_injective b (ht'.symm.trans (Sum.inl.inj hw'))
          exact (congrArg Prod.snd hw).symm.trans (congrArg (fun x : taggedVertices R => x.val.2) hEq).symm
        · rintro rfl
          exact mem_filter.mpr ⟨(mem_taggedVertices _ _ _).mp v.property,v,rfl,congrArg Sum.inl ht'⟩
      · simp only [h,ite_false,notMem_empty,iff_false]
        intro hy
        obtain ⟨_,w,hw,hw'⟩ := mem_filter.mp hy
        have hEq : v=w := L.inputToken_injective b (ht'.symm.trans (Sum.inl.inj hw'))
        exact h ((congrArg Prod.fst hw).symm.trans (congrArg (fun x : taggedVertices R => x.val.1) hEq).symm)
    rw [hPieces,ReserveRelationLibrary.rowInputCharge,← hv]
    have hCharge := L.inputSymbol_charge v
    change expandedToCharge (L.label (L.place v),L.coordinate (L.place v)) = vertexCharge v.val at hCharge
    rw [hCharge,blockCharge_eq,Fin.sum_univ_three]
    rcases v with ⟨⟨i,a⟩,ha⟩
    fin_cases i <;> simp [vertexCharge]
  | inr row =>
    have hEmpty : L.inputPiece b (.inl t) = fun _ => ∅ := by
      funext i
      refine eq_empty_iff_forall_notMem.mpr (fun x hx => ?_)
      obtain ⟨_,v,_,he⟩ := mem_filter.mp hx
      have h := congrArg Sigma.fst (Sum.inl.inj he)
      rw [ht₁] at h
      cases h
    rw [hEmpty,ReserveRelationLibrary.rowInputCharge,map_zero,blockCharge_eq]
    simp

theorem physical_reserve_blocks_balanced (L : ReserveRelationLibrary R) (hb : n < 2^b)
    (pieces : L.Occurrence b × Bool → Triple (ZMod n))
    (hDisj : ∀ i, Set.PairwiseDisjoint (↑(L.occurrences b ×ˢ (univ : Finset Bool)) : Set (L.Occurrence b × Bool))
      (fun u => pieces u i))
    (hAway : ∀ i, Disjoint (tripleUnion (L.occurrences b ×ˢ univ) pieces i) (R i))
    (hCharges : ∀ u ∈ L.occurrences b ×ˢ (univ : Finset Bool), blockCharge (pieces u) = L.copyCharge u) :
    ∀ j ∈ L.allBlocks b, BalancedZero (L.physicalBlock b pieces j) := by
  intro j hj
  have hAux := auxiliaryBlock_subset_copies L j hj
  have hLocalAway (i : Fin 3) : Disjoint (tripleUnion (L.auxiliaryBlock b j) pieces i) (L.inputPiece b j i) := by
    refine disjoint_left.mpr (fun x hx hx' => ?_)
    obtain ⟨o,ho,hx⟩ := mem_biUnion.mp hx
    exact disjoint_left.mp (hAway i) (mem_biUnion.mpr ⟨o,hAux ho,hx⟩) (mem_filter.mp hx').1
  have hLocalDisj (i : Fin 3) : Set.PairwiseDisjoint (↑(L.auxiliaryBlock b j) : Set (L.Occurrence b × Bool))
      (fun u => pieces u i) := fun _ hu _ hv hne => hDisj i (hAux hu) (hAux hv) hne
  apply (balanced_iff_charge_zero _).mpr
  change blockCharge (fun i =>
    tripleUnion ((L.auxiliaryBlock b j) ∩ (L.occurrences b ×ˢ univ)) pieces i ∪ L.inputPiece b j i) = 0
  rw [inter_eq_left.mpr hAux]
  rw [blockCharge_union hLocalAway,blockCharge_tripleUnion _ _ hLocalDisj]
  rw [sum_congr rfl (fun u hu => hCharges u (hAux hu))]
  cases j with
  | inl t =>
    have ht : t ∈ L.tokens b := by
      rcases mem_union.mp hj with h | h
      · obtain ⟨v,hv,he⟩ := mem_image.mp h
        exact Sum.inl.inj he ▸ hv
      · obtain ⟨_,_,he⟩ := mem_image.mp h
        cases he
    change (∑ o ∈ ((L.occurrences b).filter (fun o => o.1=t)).image
      (fun o => (o,(occurrenceTerm L.label L.coordinate o).2)), L.copyCharge o) +
      blockCharge (L.inputPiece b (.inl t)) = 0
    rw [sum_image (fun x _ y _ he => congrArg Prod.fst he),row_input_piece_charge L t ht]
    exact (congrArg (fun a => a+expandedToCharge (L.rowInputCharge t.1))
      (L.auxiliaryOccurrences_in_row hb t ht)).trans (neg_add_cancel _)
  | inr pq =>
    obtain ⟨p,q⟩ := pq
    have hPair : (occurrenceTerm L.label L.coordinate p).1 = (occurrenceTerm L.label L.coordinate q).1 := by
      rcases mem_union.mp hj with h | h
      · obtain ⟨_,_,he⟩ := mem_image.mp h
        cases he
      · obtain ⟨v,hv,he⟩ := mem_image.mp h
        have hEq := Sum.inr.inj he
        subst v
        exact (mem_filter.mp hv).2
    have hEmpty : L.inputPiece b (.inr (p,q)) = fun _ => ∅ := by
      funext i
      refine eq_empty_iff_forall_notMem.mpr (fun x hx => ?_)
      obtain ⟨_,v,_,he⟩ := mem_filter.mp hx
      cases he
    change (∑ o ∈ ({(p,true),(q,false)} : Finset (L.Occurrence b × Bool)), L.copyCharge o) +
      blockCharge (L.inputPiece b (.inr (p,q))) = 0
    rw [hEmpty,sum_pair (by simp),blockCharge_eq]
    simp [ReserveRelationLibrary.copyCharge,signedCharge,hPair]

end

end HarmoniousTrees.CompactDense
