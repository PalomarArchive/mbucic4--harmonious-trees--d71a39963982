module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.SymmDiff
public import Mathlib.Tactic

@[expose] public section

/-! Turn disjoint random classes into blocks of their exact requested sizes. -/

open Finset
open scoped BigOperators Classical symmDiff

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {G J : Type*} [DecidableEq G] [DecidableEq J]

theorem exists_disjoint_quota_blocks (S : Finset J) (base : Finset G) (quota : J → ℕ)
    (hQuota : ∑ j ∈ S, quota j ≤ base.card) :
    ∃ part : J → Finset G, (∀ j ∈ S, part j ⊆ base ∧ (part j).card=quota j) ∧
      Set.PairwiseDisjoint (S : Set J) part := by
  classical
  induction S using Finset.induction_on generalizing base with
  | empty => exact ⟨fun _ => ∅,by simp,by simp [Set.PairwiseDisjoint,Set.Pairwise]⟩
  | @insert j prev hj ih =>
    rw [sum_insert hj] at hQuota
    obtain ⟨B,hB,hCount⟩ := exists_subset_card_eq (show quota j ≤ base.card by omega)
    have hSize : ∑ l ∈ prev, quota l ≤ (base \ B).card := by
      rw [card_sdiff_of_subset hB,hCount]
      omega
    obtain ⟨old,hOld,hDisj⟩ := ih (base \ B) hSize
    let part := Function.update old j B
    have hAt : part j=B := Function.update_self j B old
    have hBefore (k : J) (hk : k ∈ prev) : part k=old k :=
      Function.update_of_ne (fun h : k=j => hj (h ▸ hk)) _ _
    have hAway (k : J) (hk : k ∈ prev) : Disjoint B (old k) :=
      disjoint_left.mpr (fun x hx hx' => (mem_sdiff.mp ((hOld k hk).1 hx')).2 hx)
    refine ⟨part,fun k hk => ?_,fun k hk l hl hne => ?_⟩
    · rcases mem_insert.mp hk with rfl | hk
      · rw [hAt]
        exact ⟨hB,hCount⟩
      · rw [hBefore k hk]
        exact ⟨(hOld k hk).1.trans sdiff_subset,(hOld k hk).2⟩
    · change Disjoint (part k) (part l)
      rcases mem_insert.mp hk with hk' | hk' <;> rcases mem_insert.mp hl with hl' | hl'
      · exact (hne (hk'.trans hl'.symm)).elim
      · rw [hk',hAt,hBefore l hl']
        exact hAway l hl'
      · rw [hl',hAt,hBefore k hk']
        exact (hAway k hk').symm
      · rw [hBefore k hk',hBefore l hl']
        exact hDisj hk' hl' hne

theorem adjust_disjoint_quota_blocks (S : Finset J) (base : Finset G) (old : J → Finset G)
    (hOld : ∀ j ∈ S, old j ⊆ base) (hDisj : Set.PairwiseDisjoint (S : Set J) old)
    (quota : J → ℕ) (hQuota : ∑ j ∈ S, quota j ≤ base.card) :
    ∃ part : J → Finset G, (∀ j ∈ S, part j ⊆ base ∧ (part j).card=quota j) ∧
      Set.PairwiseDisjoint (S : Set J) part ∧
      ∀ j ∈ S, (part j ∆ old j).card ≤ ((old j).card-quota j)+(quota j-(old j).card) := by
  classical
  have hKept (j : J) : ∃ B : Finset G, B ⊆ old j ∧ B.card=min (old j).card (quota j) :=
    exists_subset_card_eq (min_le_left _ _)
  choose core hCore hCoreCard using hKept
  let used := S.biUnion core
  let left := base \ used
  let deficit (j : J) := quota j-(core j).card
  have hCoreDisj : Set.PairwiseDisjoint (S : Set J) core := fun i hi j hj hne =>
    (hDisj hi hj hne).mono (hCore i) (hCore j)
  have hUsed : used ⊆ base := by
    intro x hx
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
    exact hOld j hj (hCore j hx)
  have hCountUsed : used.card = ∑ j ∈ S, (core j).card := card_biUnion hCoreDisj
  have hDef : (∑ j ∈ S, deficit j)+(∑ j ∈ S, (core j).card) = ∑ j ∈ S, quota j := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    exact Nat.sub_add_cancel ((hCoreCard j).trans_le (min_le_right _ _))
  have hFit : ∑ j ∈ S, deficit j ≤ left.card := by
    rw [card_sdiff_of_subset hUsed,hCountUsed]
    omega
  obtain ⟨additions,hAdd,hSep⟩ := exists_disjoint_quota_blocks S left deficit hFit
  let part (j : J) := core j ∪ additions j
  have hFresh (i j : J) (hi : i ∈ S) (hj : j ∈ S) : Disjoint (core i) (additions j) :=
    disjoint_left.mpr (fun x hx hx' => (mem_sdiff.mp ((hAdd j hj).1 hx')).2 (mem_biUnion.mpr ⟨i,hi,hx⟩))
  refine ⟨part,fun j hj => ⟨?_ ,?_⟩,fun i hi j hj hne => ?_,fun j hj => ?_⟩
  · exact union_subset ((hCore j).trans (hOld j hj)) ((hAdd j hj).1.trans sdiff_subset)
  · change (core j ∪ additions j).card = _
    rw [card_union_of_disjoint (hFresh j j hj hj),(hAdd j hj).2]
    have hh := (hCoreCard j).trans_le (min_le_right _ _)
    dsimp only [deficit]
    omega
  · apply disjoint_left.mpr
    intro x hx hx'
    rcases mem_union.mp hx with h1 | h1 <;> rcases mem_union.mp hx' with h2 | h2
    · exact disjoint_left.mp (hCoreDisj hi hj hne) h1 h2
    · exact disjoint_left.mp (hFresh i j hi hj) h1 h2
    · exact disjoint_left.mp ((hFresh j i hj hi).symm) h1 h2
    · exact disjoint_left.mp (hSep hi hj hne) h1 h2
  · have hChange : (part j ∆ old j) ⊆ (old j \ core j) ∪ additions j := by
      intro x hx
      rcases mem_symmDiff.mp hx with ⟨hx,hn⟩ | ⟨hx,hn⟩
      · rcases mem_union.mp hx with hc | ha
        · exact (hn (hCore j hc)).elim
        · exact mem_union_right _ ha
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,fun hc => hn (mem_union_left _ hc)⟩)
    refine (card_le_card hChange).trans ((card_union_le _ _).trans_eq ?_)
    rw [card_sdiff_of_subset (hCore j),(hAdd j hj).2]
    dsimp only [deficit]
    rw [hCoreCard]
    omega

end

end HarmoniousTrees.CompactDense
