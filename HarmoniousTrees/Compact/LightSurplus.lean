module

public import HarmoniousTrees.Compact.RankedChildPacking

@[expose] public section

/-! Only the two heavy bipartition classes contribute to the unmatched
leaf shift budget. The forced singleton vertices have weight zero. -/

namespace HarmoniousTrees.Compact.GroupedRankPairs

open HarmoniousTrees.Opposite
open scoped BigOperators

variable {Index : Type*} [Fintype Index] {classes : Index → Finset ℕ}
  {exceptions : Finset ℕ} {L : ℕ} (P : GroupedRankPairs classes exceptions L)

theorem weighted_surplus_zero_exceptions
    (w a : ℕ → ℝ) (hW : Antitone w) (hLast : w (L+1) = 0)
    (hExceptions : ∀ r ∈ exceptions, w r = 0)
    {C : ℝ} (hC : 0 ≤ C) (hA : ∀ p ∈ P.pairs, a p.1 ≤ C*p.1) :
    ∑ p ∈ P.pairs, a p.1*(w p.1-w p.2) ≤
      (Fintype.card Index : ℝ)*C* ∑ r ∈ Finset.Ico 1 (L+1), w r := by
  classical
  let genuine := P.pairs.filter (fun p => p.1 ∉ exceptions)
  have hSubset : genuine ⊆ P.pairs := Finset.filter_subset _ _
  have hSmall (r : ℕ) : (crossingAt genuine r).card ≤ Fintype.card Index := by
    have hSub : crossingAt genuine r ⊆
        Finset.univ.biUnion (fun i => crossingAt (P.classPairs i).pairs r) := by
      intro p hp
      obtain ⟨hp',hb⟩ := Finset.mem_filter.mp hp
      obtain ⟨hPair,hNo⟩ := Finset.mem_filter.mp hp'
      rcases (P.source p).mp hPair with ⟨i,hi⟩|⟨he,_⟩
      · exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hi,hb⟩⟩
      · exact (hNo he).elim
    apply (Finset.card_le_card hSub).trans
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _i : Index, 1 := Finset.sum_le_sum (fun i _ => (P.classPairs i).at_most_one_crossing r)
      _ = _ := by simp
  have hSum : ∑ p ∈ genuine, a p.1*(w p.1-w p.2) =
      ∑ p ∈ P.pairs, a p.1*(w p.1-w p.2) := by
    apply Finset.sum_subset hSubset
    intro p hp hn
    have ht : p.1 ∈ exceptions := by
      by_contra ht
      exact hn (Finset.mem_filter.mpr ⟨hp,ht⟩)
    have h₂ := P.rankBounds p hp
    have hh₁ := hW h₂.2.1.le
    have hh₂ := hW h₂.2.2
    rw [hExceptions _ ht] at hh₁
    rw [hLast] at hh₂
    have hZero : w p.2 = 0 := le_antisymm hh₁ hh₂
    simp [hExceptions _ ht,hZero]
  rw [← hSum]
  apply weighted_pair_surplus L (Fintype.card Index) genuine _ _ w a hW hLast hC
    (fun p hp => hA p (hSubset hp))
  · intro p hp
    obtain ⟨h1,h2,h3⟩ := P.rankBounds p (hSubset hp)
    exact ⟨h1,h2.le,h3⟩
  · exact fun r _ => hSmall r

theorem unmatched_leaf_shifts_bound_zero_exceptions {Leaf : Type*} (weight : ℕ → ℕ)
    (plan : ∀ pair : P.pairs, ReservedChildPacking Leaf weight pair.val)
    (magnitude : ℕ → ℤ) (hOrder : Antitone weight) (hLast : weight (L+1) = 0)
    (hNone : ∀ r ∈ exceptions, weight r = 0) {C : ℝ} (hC : 0 ≤ C)
    (hMag : ∀ p ∈ P.pairs, (magnitude p.1:ℝ) ≤ C*p.1) :
    ((P.unmatchedChildrenShifts weight plan magnitude).sum:ℝ) ≤
      (Fintype.card Index : ℝ)*C* ∑ r ∈ Finset.Ico 1 (L+1), (weight r:ℝ) := by
  rw [P.unmatchedChildrenShifts_sum weight plan magnitude]
  push_cast
  exact P.weighted_surplus_zero_exceptions (fun r => (weight r:ℝ)) (fun r => (magnitude r:ℝ))
    (fun a b hab => by change (weight b:ℝ) ≤ (weight a:ℝ); exact_mod_cast hOrder hab)
    (by simp [hLast])
    (fun r hr => by simp [hNone r hr]) hC hMag

end HarmoniousTrees.Compact.GroupedRankPairs
