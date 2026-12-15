module

public import HarmoniousTrees.Compact.ExactOccurrencePairs

@[expose] public section

/-! The chosen relation blocks and opposite-sign pairs partition all auxiliary copies. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {O J A : Type*} [DecidableEq O] [DecidableEq J] [DecidableEq A]

def auxiliaryCopiesBlock (occurrences : Finset O) (owner : O → J) (positive : O → Bool) :
    J ⊕ (O × O) → Finset (O × Bool)
  | .inl j => (occurrences.filter (fun o => owner o=j)).image (fun o => (o,positive o))
  | .inr (p,q) => {(p,true),(q,false)}

private theorem pair_components {a b c d : O} (h : (a,b)=(c,d)) : a=c ∧ b=d :=
  ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem partition_auxiliary_copies (occurrences : Finset O) (rows : Finset J)
    (owner : O → J) (symbol : O → A) (positive : O → Bool)
    (hCancel : ∀ a, (∑ o ∈ occurrences.filter (fun o => owner o ∈ rows ∧ symbol o=a),
      if positive o then (1 : ℤ) else -1) = 0) :
    ∃ selected : Finset (J ⊕ (O × O)),
      (∀ j : J, Sum.inl j ∈ selected ↔ j ∈ rows) ∧
      (∀ p q, Sum.inr (p,q) ∈ selected → p ∈ occurrences ∧ q ∈ occurrences ∧ symbol p = symbol q) ∧
      Set.PairwiseDisjoint (selected : Set (J ⊕ (O × O))) (auxiliaryCopiesBlock occurrences owner positive) ∧
      selected.biUnion (auxiliaryCopiesBlock occurrences owner positive) = occurrences ×ˢ (univ : Finset Bool) := by
  classical
  let used := occurrences.filter (fun o => owner o ∈ rows)
  have hCancel' (a : A) : (∑ o ∈ used.filter (fun o => symbol o=a),
      if positive o then (1 : ℤ) else -1) = 0 := by
    simpa only [used, filter_filter, and_comm] using hCancel a
  obtain ⟨pairing⟩ := pair_unused_copies occurrences used (filter_subset _ _) symbol positive hCancel'
  let positives := occurrences \ positiveUsed used positive
  let negatives := occurrences \ negativeUsed used positive
  let p (v : positives) : O × O := (v.val,(pairing.swap v).val)
  let pairs := (univ : Finset positives).image p
  let selected := rows.image (Sum.inl : J → J ⊕ (O × O)) ∪ pairs.image Sum.inr
  let B := auxiliaryCopiesBlock occurrences owner positive
  have hRow (j : J) : Sum.inl j ∈ selected ↔ j ∈ rows := by
    simp [selected]
  have hPair (u v : O) : Sum.inr (u,v) ∈ selected ↔ ∃ x : positives, p x = (u,v) := by
    simp [selected,pairs]
  have hEnds (x : positives) : x.val ∈ occurrences ∧ (pairing.swap x).val ∈ occurrences :=
    ⟨(mem_sdiff.mp x.property).1,(mem_sdiff.mp (pairing.swap x).property).1⟩
  have hRowMem (j : J) (o : O) (s : Bool) :
      (o,s) ∈ B (Sum.inl j) ↔ o ∈ occurrences ∧ owner o=j ∧ positive o=s := by
    simp [B,auxiliaryCopiesBlock,and_assoc]
  have hBlockMem (u v o : O) (s : Bool) :
      (o,s) ∈ B (Sum.inr (u,v)) ↔ (o=u ∧ s=true) ∨ (o=v ∧ s=false) := by
    simp [B,auxiliaryCopiesBlock]
  have hAvoidPos (x : positives) : ¬(owner x.val ∈ rows ∧ positive x.val = true) := by
    intro h
    exact (mem_sdiff.mp x.property).2 (mem_filter.mpr ⟨mem_filter.mpr ⟨(hEnds x).1,h.1⟩,h.2⟩)
  have hAvoidNeg (x : positives) : ¬(owner (pairing.swap x).val ∈ rows ∧ positive (pairing.swap x).val = false) := by
    intro h
    exact (mem_sdiff.mp (pairing.swap x).property).2
      (mem_filter.mpr ⟨mem_filter.mpr ⟨(hEnds x).2,h.1⟩,h.2⟩)
  refine ⟨selected,hRow,?_,?_,?_⟩
  · intro u v h
    obtain ⟨x,hx⟩ := (hPair u v).mp h
    rcases pair_components hx with ⟨hu,hv⟩
    exact ⟨hu ▸ (hEnds x).1,hv ▸ (hEnds x).2,hu ▸ hv ▸ (pairing.same_symbol x).symm⟩
  · intro a ha b hb hne
    change Disjoint (B a) (B b)
    apply disjoint_left.mpr
    rintro ⟨o,s⟩ ho₁ ho₂
    rcases a with j | ⟨u,v⟩ <;> rcases b with l | ⟨u',v'⟩
    · exact hne (congrArg Sum.inl (((hRowMem j o s).mp ho₁).2.1.symm.trans ((hRowMem l o s).mp ho₂).2.1))
    · obtain ⟨x,hx⟩ := (hPair u' v').mp hb
      rcases pair_components hx with ⟨rfl,rfl⟩
      obtain ⟨_,hOwner,hSign⟩ := (hRowMem j o s).mp ho₁
      rcases (hBlockMem _ _ o s).mp ho₂ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hAvoidPos x ⟨hOwner.symm ▸ (hRow j).mp ha,hSign⟩
      · exact hAvoidNeg x ⟨hOwner.symm ▸ (hRow j).mp ha,hSign⟩
    · obtain ⟨x,hx⟩ := (hPair u v).mp ha
      rcases pair_components hx with ⟨rfl,rfl⟩
      obtain ⟨_,hOwner,hSign⟩ := (hRowMem l o s).mp ho₂
      rcases (hBlockMem _ _ o s).mp ho₁ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hAvoidPos x ⟨hOwner.symm ▸ (hRow l).mp hb,hSign⟩
      · exact hAvoidNeg x ⟨hOwner.symm ▸ (hRow l).mp hb,hSign⟩
    · obtain ⟨x,hx⟩ := (hPair u v).mp ha
      obtain ⟨y,hy⟩ := (hPair u' v').mp hb
      rcases pair_components hx with ⟨rfl,rfl⟩
      rcases pair_components hy with ⟨rfl,rfl⟩
      apply hne
      apply congrArg Sum.inr
      apply congrArg p
      rcases (hBlockMem _ _ o s).mp ho₁ with ⟨hxo,rfl⟩ | ⟨hxo,rfl⟩
      · exact Subtype.ext (hxo.symm.trans (((hBlockMem _ _ o true).mp ho₂).resolve_right
          (fun h => Bool.noConfusion h.2)).1)
      · apply pairing.swap.injective
        exact Subtype.ext (hxo.symm.trans (((hBlockMem _ _ o false).mp ho₂).resolve_left
          (fun h => Bool.noConfusion h.2)).1)
  · ext ⟨o,s⟩
    simp only [mem_biUnion,mem_product,mem_univ,and_true]
    constructor
    · rintro ⟨j,hj,hMember⟩
      rcases j with l | ⟨p',q'⟩
      · exact ((hRowMem l o s).mp hMember).1
      · obtain ⟨x,hx⟩ := (hPair p' q').mp hj
        rcases pair_components hx with ⟨rfl,rfl⟩
        rcases (hBlockMem _ _ o s).mp hMember with ⟨rfl,_⟩ | ⟨rfl,_⟩
        · exact (hEnds x).1
        · exact (hEnds x).2
    · intro ho
      by_cases hUsed : owner o ∈ rows ∧ positive o=s
      · exact ⟨Sum.inl (owner o),(hRow _).mpr hUsed.1,(hRowMem _ _ _).mpr ⟨ho,rfl,hUsed.2⟩⟩
      · cases s
        · have hNeg : o ∈ negatives := mem_sdiff.mpr ⟨ho,fun h => hUsed
            ⟨(mem_filter.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩⟩
          let v : negatives := ⟨o,hNeg⟩
          let x := pairing.swap.symm v
          have hx : (pairing.swap x).val = o := congrArg Subtype.val (pairing.swap.apply_symm_apply v)
          refine ⟨Sum.inr (p x),(hPair _ _).mpr ⟨x,rfl⟩,(hBlockMem _ _ _ _).mpr (Or.inr ⟨hx.symm,rfl⟩)⟩
        · have hPos : o ∈ positives := mem_sdiff.mpr ⟨ho,fun h => hUsed
            ⟨(mem_filter.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩⟩
          let x : positives := ⟨o,hPos⟩
          exact ⟨Sum.inr (p x),(hPair _ _).mpr ⟨x,rfl⟩,(hBlockMem _ _ _ _).mpr (Or.inl ⟨rfl,rfl⟩)⟩

end

end HarmoniousTrees.CompactDense
