module

public import HarmoniousTrees.Compact.ConsecutivePairs

@[expose] public section

/-! Combine the consecutive classes and exceptional singletons into the
rank groups used for the displacement bound. -/

namespace HarmoniousTrees.Compact

open _root_.HarmoniousTrees.Opposite
open scoped BigOperators

variable {Index : Type*} [Fintype Index]

structure GroupedRankPairs (classes : Index → Finset ℕ) (exceptions : Finset ℕ) (L : ℕ) where
  classPairs : ∀ i, ConsecutivePairs (classes i) L
  pairs : Finset (ℕ × ℕ)
  source : ∀ p, p ∈ pairs ↔ (∃ i, p ∈ (classPairs i).pairs) ∨ p.1 ∈ exceptions ∧ p.2 = L + 1
  rankBounds : ∀ p ∈ pairs, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ L + 1
  cover : ∀ r ∈ Finset.Icc 1 L, ∃! p, p ∈ pairs ∧ (p.1 = r ∨ p.2 = r)
  crossings : ∀ r, (crossingAt pairs r).card ≤ Fintype.card Index + exceptions.card

/-- Pair consecutively in each class, keep the exceptional ranks single,
and charge at most one crossing per class and one per exception. -/
theorem exists_grouped_rank_pairs (classes : Index → Finset ℕ) (exceptions : Finset ℕ) (L : ℕ)
    (hClassRange : ∀ i, classes i ⊆ Finset.Icc 1 L)
    (hExRange : exceptions ⊆ Finset.Icc 1 L)
    (hClassDisj : ∀ {i j}, i ≠ j → Disjoint (classes i) (classes j))
    (hExDisj : ∀ i, Disjoint exceptions (classes i))
    (hCover : ∀ r ∈ Finset.Icc 1 L, r ∈ exceptions ∨ ∃ i, r ∈ classes i) :
    Nonempty (GroupedRankPairs classes exceptions L) := by
  classical
  let plan (i : Index) := Classical.choice (exists_consecutive_pairs (classes i) L
    (fun r hr => (Finset.mem_Icc.mp (hClassRange i hr)).2))
  let listPairs := Finset.univ.biUnion (fun i => (plan i).pairs)
  let singletons := exceptions.image (fun r => (r, L + 1))
  let all := listPairs ∪ singletons
  have hSource (p : ℕ × ℕ) : p ∈ all ↔ (∃ i, p ∈ (plan i).pairs) ∨ p.1 ∈ exceptions ∧ p.2 = L + 1 := by
    simp only [all, listPairs, singletons, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_univ, true_and]
    apply or_congr_right
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨hr, rfl⟩
    · exact fun ⟨hr, hr'⟩ => ⟨p.1, hr, Prod.ext rfl hr'.symm⟩
  have hBounds (p : ℕ × ℕ) (hp : p ∈ all) : 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ L + 1 := by
    rcases (hSource p).mp hp with ⟨i, hi⟩ | ⟨hr, hr'⟩
    · have hFirst := Finset.mem_Icc.mp (hClassRange i ((plan i).first_mem p hi))
      have hSecond := (plan i).second_mem p hi
      refine ⟨hFirst.1, (plan i).ascending p hi, ?_⟩
      rcases hSecond with h | h
      · exact (Finset.mem_Icc.mp (hClassRange i h)).2.trans (Nat.le_succ _)
      · omega
    · have hFirst := Finset.mem_Icc.mp (hExRange hr)
      omega
  have hReach (r : ℕ) (hr : r ≤ L) (p : ℕ × ℕ) (hp : p ∈ all) (he : p.1 = r ∨ p.2 = r) :
      (∃ i, p ∈ (plan i).pairs ∧ r ∈ classes i) ∨ r ∈ exceptions ∧ p = (r, L + 1) := by
    rcases (hSource p).mp hp with ⟨i, hi⟩ | ⟨hFirst, hSecond⟩
    · refine Or.inl ⟨i, hi, ?_⟩
      rcases he with he | he
      · exact he ▸ (plan i).first_mem p hi
      · have hn : p.2 ≠ L + 1 := by omega
        exact he ▸ ((plan i).second_mem p hi).resolve_right hn
    · have h : p.1 = r := he.resolve_right (by omega)
      exact Or.inr ⟨h ▸ hFirst, Prod.ext h hSecond⟩
  have hCover' (r : ℕ) (hr : r ∈ Finset.Icc 1 L) : ∃! p, p ∈ all ∧ (p.1 = r ∨ p.2 = r) := by
    have hMax := (Finset.mem_Icc.mp hr).2
    rcases hCover r hr with hEx | ⟨i, hI⟩
    · refine ⟨(r, L + 1), ⟨(hSource _).mpr (Or.inr ⟨hEx, rfl⟩), Or.inl rfl⟩, ?_⟩
      rintro p ⟨hp, he⟩
      rcases hReach r hMax p hp he with ⟨j, _, hJ⟩ | ⟨_, hh⟩
      · exact (Finset.disjoint_left.mp (hExDisj j) hEx hJ).elim
      · exact hh
    · obtain ⟨p, ⟨hp, he⟩, hUnique⟩ := (plan i).cover r hI
      refine ⟨p, ⟨(hSource p).mpr (Or.inl ⟨i, hp⟩), he⟩, ?_⟩
      rintro q ⟨hq, hqR⟩
      rcases hReach r hMax q hq hqR with ⟨j, hJ, hJr⟩ | ⟨hEx, _⟩
      · have hij : i = j := by
          by_contra h
          exact Finset.disjoint_left.mp (hClassDisj h) hI hJr
        subst j
        exact hUnique q ⟨hJ, hqR⟩
      · exact (Finset.disjoint_left.mp (hExDisj i) hEx hI).elim
  have hCross (r : ℕ) : (crossingAt all r).card ≤ Fintype.card Index + exceptions.card := by
    have hSub : crossingAt all r ⊆
        (Finset.univ.biUnion (fun i => crossingAt (plan i).pairs r)) ∪ singletons := by
      intro p hp
      obtain ⟨hp', hb⟩ := Finset.mem_filter.mp hp
      rcases Finset.mem_union.mp hp' with h | h
      · obtain ⟨i, hi, hj⟩ := Finset.mem_biUnion.mp h
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hj, hb⟩⟩)
      · exact Finset.mem_union_right _ h
    apply (Finset.card_le_card hSub).trans
    apply (Finset.card_union_le _ _).trans
    refine Nat.add_le_add (Finset.card_biUnion_le.trans ?_) Finset.card_image_le
    calc
      _ ≤ ∑ _i : Index, 1 := Finset.sum_le_sum (fun i _ => (plan i).at_most_one_crossing r)
      _ = _ := by simp
  exact ⟨⟨plan, all, hSource, hBounds, hCover', hCross⟩⟩

theorem GroupedRankPairs.weighted_surplus {classes : Index → Finset ℕ} {exceptions : Finset ℕ} {L : ℕ}
    (P : GroupedRankPairs classes exceptions L) (w a : ℕ → ℝ) (hW : Antitone w) (hLast : w (L + 1) = 0)
    {C : ℝ} (hC : 0 ≤ C) (hA : ∀ p ∈ P.pairs, a p.1 ≤ C * p.1) :
    ∑ p ∈ P.pairs, a p.1 * (w p.1 - w p.2) ≤
      ((Fintype.card Index + exceptions.card : ℕ) : ℝ) * C * ∑ r ∈ Finset.Ico 1 (L + 1), w r := by
  apply weighted_pair_surplus L (Fintype.card Index + exceptions.card) P.pairs _ _ w a hW hLast hC hA
  · intro p hp
    obtain ⟨h1, h2, h3⟩ := P.rankBounds p hp
    exact ⟨h1, h2.le, h3⟩
  · exact fun r _ => P.crossings r

end HarmoniousTrees.Compact
