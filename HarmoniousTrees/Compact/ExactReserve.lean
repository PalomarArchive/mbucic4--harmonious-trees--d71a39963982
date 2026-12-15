module

public import HarmoniousTrees.Compact.ExactWeightGeometry
public import HarmoniousTrees.HallPaigeGreedy

@[expose] public section

/-! Cover the greedy remainder with pairs from the separate reserve. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

open DenseExact HallPaige

variable {n : ℕ} [NeZero n]

noncomputable section

def pairsFor (R : CyclicParts n) (j k : Fin 3) (a : ZMod n) : Finset (ZMod n) :=
  (R j).filter (fun y => -a-y ∈ R k)

theorem fan_of_reserve_pairs (R : CyclicParts n) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a : ZMod n) :
    ∃ C : Finset (CyclicEdge n), CompletionFan C R i a ∧ C.card = (pairsFor R j k a).card := by
  let A : CyclicParts n := fun l => if l = i then {a} else R l
  let C := (zeroSumEdges A).filter (fun e => e i = a)
  have ha : a ∈ A i := by simp [A]
  have hCard := sum_exact_neighbours A hij hik hjk ha (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one, ← sum_filter] at hCard
  have hA (l : Fin 3) (hl : l ≠ i) : A l = R l := ite_eq_right hl
  rw [hA j hij.symm, hA k hik.symm] at hCard
  have hCast : (C.card : ℝ) = ((pairsFor R j k a).card : ℝ) := by
    change (((zeroSumEdges A).filter (fun e => e i = a)).card : ℝ) =
      ((R j).filter (fun y => -a-y ∈ R k)).card
    simpa only [sum_const, nsmul_eq_mul, mul_one] using hCard
  refine ⟨C, ⟨?_, ?_⟩, by exact_mod_cast hCast⟩
  · intro e he
    obtain ⟨hZ, hi⟩ := mem_filter.1 he
    obtain ⟨hSum,hPart⟩ := (mem_filter.1 hZ).2
    exact ⟨hi, hSum, fun l hl => hA l hl ▸ hPart l⟩
  · intro l hl e he f hf hEq
    obtain ⟨heZ, heI⟩ := mem_filter.1 he
    obtain ⟨hfZ, hfI⟩ := mem_filter.1 hf
    exact zeroSum_linear (mem_filter.1 heZ).2.1 (mem_filter.1 hfZ).2.1 hl.symm (heI.trans hfI.symm) hEq

/-- The reserve column of the compact appendix may be any collection of fans
centred at the finitely many vertices left by the preliminary matching. -/
theorem finish_with_pair_reserve {A Abs R : CyclicParts n} {M : Finset (CyclicEdge n)} {L : ℕ}
    (hA : BalancedZero A) (hAbsSub : ∀ i, Abs i ⊆ A i)
    (hRSub : ∀ i, R i ⊆ A i \ Abs i)
    (hAbsorbs : ∀ S : CyclicParts n, BalancedZero S → (∀ i, S i ⊆ R i) →
      PerfectZeroSumMatching (fun i => Abs i ∪ S i))
    (hM : Matching M) (hMSub : ∀ i, covered M i ⊆ (A i \ Abs i) \ R i)
    (hMissed : ∀ i, (((A i \ Abs i) \ R i) \ covered M i).card ≤ L)
    (hFans : ∀ i a, a ∈ (A i \ Abs i) \ R i → ∃ C : Finset (CyclicEdge n),
      CompletionFan C R i a ∧ 6*L < C.card) : PerfectZeroSumMatching A := by
  classical
  let B : CyclicParts n := fun i => (A i \ Abs i) \ covered M i
  let T := taggedVertices (fun i => B i \ R i)
  have hAbs : BalancedZero Abs := by
    have h : PerfectZeroSumMatching Abs := by
      simpa using hAbsorbs (fun _ => ∅) ⟨fun _ => rfl, by simp⟩ (fun _ => empty_subset _)
    obtain ⟨M',hM',rfl⟩ := exists_matching_of_perfect h
    exact hM'.balanced
  have hMSub' (i) : covered M i ⊆ A i \ Abs i := (hMSub i).trans sdiff_subset
  have hB := balanced_difference (balanced_difference hA hAbs hAbsSub) hM.balanced hMSub'
  have hRB (i) : R i ⊆ B i := by
    intro x hx
    exact mem_sdiff.2 ⟨hRSub i hx, fun hm => (mem_sdiff.1 (hMSub i hm)).2 hx⟩
  have hSets (i) : B i \ R i = ((A i \ Abs i) \ R i) \ covered M i := by
    ext x
    simp only [B, mem_sdiff]
    tauto
  have hT : T.card ≤ 3*L := by
    rw [card_taggedVertices,tripleSize]
    have h := sum_le_sum (fun i (_ : i ∈ univ) => show (B i \ R i).card ≤ L by rw [hSets i]; exact hMissed i)
    simpa using h
  have hTargets (v : Fin 3 × ZMod n) (hv : v ∈ T) : v.2 ∈ B v.1 :=
    (mem_sdiff.1 ((mem_taggedVertices _ _ _).1 hv)).1
  have hFanB (v : Fin 3 × ZMod n) (hv : v ∈ T) :
      ∃ C : Finset (CyclicEdge n), CompletionFan C B v.1 v.2 ∧ 2*T.card < C.card := by
    have hv' := (mem_taggedVertices _ _ _).1 hv
    rw [hSets v.1] at hv'
    obtain ⟨C,hFan,hSize⟩ := hFans v.1 v.2 (mem_sdiff.1 hv').1
    refine ⟨C, ⟨?_, hFan.2⟩, by omega⟩
    intro e he
    obtain ⟨hAt,hZero,hOther⟩ := hFan.1 e he
    exact ⟨hAt,hZero,fun l hl => hRB l (hOther l hl)⟩
  obtain ⟨N,hN,hNSub,hNCover,_⟩ := cover_finset B T hTargets hFanB
  let S : CyclicParts n := fun i => B i \ covered N i
  have hSB : BalancedZero S := balanced_difference hB hN.balanced hNSub
  have hSR (i) : S i ⊆ R i := by
    intro x hx
    by_contra hxR
    have hTarget : (i,x) ∈ T := (mem_taggedVertices _ _ _).2 (mem_sdiff.2 ⟨(mem_sdiff.1 hx).1,hxR⟩)
    exact (mem_sdiff.1 hx).2 (hNCover (i,x) hTarget)
  have hAbsS := hAbsorbs S hSB hSR
  have hDisj₁ (i : Fin 3) : Disjoint (covered N i) (Abs i ∪ S i) := by
    apply Finset.disjoint_left.2
    intro x hx hx'
    rcases mem_union.1 hx' with hx' | hx'
    · exact (mem_sdiff.1 (mem_sdiff.1 (hNSub i hx)).1).2 hx'
    · exact (mem_sdiff.1 hx').2 hx
  have hDisj₂ (i : Fin 3) : Disjoint (covered M i) (covered N i ∪ (Abs i ∪ S i)) := by
    apply Finset.disjoint_left.2
    intro x hx hx'
    rcases mem_union.1 hx' with hx' | hx'
    · exact (mem_sdiff.1 (hNSub i hx')).2 hx
    · rcases mem_union.1 hx' with hx' | hx'
      · exact (mem_sdiff.1 (hMSub' i hx)).2 hx'
      · exact (mem_sdiff.1 (mem_sdiff.1 hx').1).2 hx
  have hFinish := perfect_union hM.perfect_covered (perfect_union hN.perfect_covered hAbsS hDisj₁) hDisj₂
  have hSet : (fun i => covered M i ∪ (covered N i ∪ (Abs i ∪ S i))) = A := by
    funext i
    ext x
    simp only [mem_union, S, B, mem_sdiff]
    constructor
    · rintro (h | h | h | h)
      · exact (mem_sdiff.1 (hMSub' i h)).1
      · exact (mem_sdiff.1 (mem_sdiff.1 (hNSub i h)).1).1
      · exact hAbsSub i h
      · exact h.1.1.1
    · intro hx
      by_cases h1 : x ∈ covered M i
      · exact Or.inl h1
      by_cases h2 : x ∈ covered N i
      · exact Or.inr (Or.inl h2)
      by_cases h3 : x ∈ Abs i
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr ⟨⟨⟨hx,h3⟩,h1⟩,h2⟩))
  rwa [hSet] at hFinish

end

end HarmoniousTrees.CompactDense
