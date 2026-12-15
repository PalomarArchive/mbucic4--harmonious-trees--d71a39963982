module

public import HarmoniousTrees.Compact.ExactBlockAssembly

@[expose] public section

/-! Pack the local two-matching blocks while tracking the total reserve cost. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

open DenseExact HallPaige

variable {G J : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq J]

private theorem tripleSize_union_le (A B : Triple G) :
    tripleSize (fun i => A i ∪ B i) ≤ tripleSize A+tripleSize B := by
  rw [tripleSize,tripleSize,tripleSize,← sum_add_distrib]
  exact sum_le_sum (fun i _ => card_union_le _ _)

/-- Each block is placed in the ambient parts outside the prescribed
forbidden sets and the sites used by previously placed blocks. -/
theorem pack_block_matchings (all : Finset J) (ambient forbidden : Triple G)
    (block : J → Triple G) (cost : J → ℕ) (budget : ℕ)
    (hBudget : tripleSize forbidden + ∑ j ∈ all, cost j ≤ budget)
    (hPlace : ∀ j ∈ all, ∀ F : Triple G, (∀ i, forbidden i ⊆ F i) → tripleSize F ≤ budget →
      ∃ E : Triple G, (∀ i, E i ⊆ ambient i \ F i) ∧ tripleSize E ≤ cost j ∧
        PerfectZeroSumMatching E ∧ PerfectZeroSumMatching (fun i => E i ∪ block j i)) :
    ∃ new : J → Triple G,
      (∀ j ∈ all, ∀ i, new j i ⊆ ambient i \ forbidden i) ∧
      (∀ i, Set.PairwiseDisjoint (all : Set J) (fun j => new j i)) ∧
      (∀ j ∈ all, PerfectZeroSumMatching (new j)) ∧
      (∀ j ∈ all, PerfectZeroSumMatching (fun i => new j i ∪ block j i)) ∧
        tripleSize (tripleUnion all new) ≤ ∑ j ∈ all, cost j := by
  classical
  induction all using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => ∅, by simp, by simp [Set.PairwiseDisjoint,Set.Pairwise],
      by simp,by simp,?_⟩
    simp [tripleUnion,tripleSize]
  | @insert j prev hj ih =>
    have hPrevBudget : tripleSize forbidden + ∑ b ∈ prev, cost b ≤ budget := by
      rw [sum_insert hj] at hBudget
      omega
    obtain ⟨new,hAmbient,hSeparate,hAlone,hWith,hCost⟩ := ih hPrevBudget
      (fun b hb => hPlace b (mem_insert_of_mem hb))
    let F : Triple G := fun i => forbidden i ∪ tripleUnion prev new i
    have hF : tripleSize F ≤ budget := (tripleSize_union_le _ _).trans
      ((Nat.add_le_add_left hCost _).trans hPrevBudget)
    obtain ⟨E,hE,hECost,hEAlone,hEWith⟩ :=
      hPlace j (mem_insert_self _ _) F (fun _ _ hx => mem_union_left _ hx) hF
    let updated := Function.update new j E
    have hAt : updated j = E := Function.update_self j E new
    have hRest (b : J) (hb : b ∈ prev) : updated b = new b :=
      Function.update_of_ne (fun h : b = j => hj (h ▸ hb)) E new
    have hCombined (i : Fin 3) : tripleUnion (insert j prev) updated i = E i ∪ tripleUnion prev new i := by
      rw [tripleUnion,biUnion_insert,hAt]
      congr 1
      exact biUnion_congr rfl (fun b hb => congrFun (hRest b hb) i)
    have hDisj (i : Fin 3) (b : J) (hb : b ∈ prev) : Disjoint (E i) (new b i) := by
      apply disjoint_left.mpr
      intro x hx hMember
      exact (mem_sdiff.mp (hE i hx)).2 (mem_union_right _ (mem_biUnion.mpr ⟨b,hb,hMember⟩))
    refine ⟨updated,?_,?_,?_,?_,?_⟩
    · intro b hb i
      rcases mem_insert.mp hb with rfl | hb
      · rw [hAt]
        intro x hx
        obtain ⟨hA,hF⟩ := mem_sdiff.mp (hE i hx)
        exact mem_sdiff.mpr ⟨hA,fun hf => hF (mem_union_left _ hf)⟩
      · rw [hRest b hb]
        exact hAmbient b hb i
    · intro i a ha b hb hne
      change Disjoint (updated a i) (updated b i)
      rcases mem_insert.mp ha with ha' | ha' <;> rcases mem_insert.mp hb with hb' | hb'
      · exact (hne (ha'.trans hb'.symm)).elim
      · rw [ha',hAt,hRest b hb']
        exact hDisj i b hb'
      · rw [hb',hAt,hRest a ha']
        exact (hDisj i a ha').symm
      · rw [hRest a ha',hRest b hb']
        exact hSeparate i ha' hb' hne
    · intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · rwa [hAt]
      · rw [hRest b hb]
        exact hAlone b hb
    · intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · simpa only [hAt] using hEWith
      · simpa only [hRest b hb] using hWith b hb
    · have hSet : tripleUnion (insert j prev) updated = (fun i => E i ∪ tripleUnion prev new i) :=
        funext hCombined
      rw [hSet,sum_insert hj]
      exact (tripleSize_union_le _ _).trans (Nat.add_le_add hECost hCost)

/-- Place a family of blocks with controlled total cost and use its partitions
to absorb every balanced subset of the reserve. -/
theorem pack_universal_absorber (all : Finset J) (ambient forbidden Aux R : Triple G)
    (block : J → Triple G) (cost : J → ℕ) (budget : ℕ)
    (hBudget : tripleSize forbidden + ∑ j ∈ all, cost j ≤ budget)
    (hBlocks : ∀ j i, block j i ⊆ forbidden i)
    (hAux : ∀ i, Aux i ⊆ ambient i \ R i)
    (hR : ∀ i, R i ⊆ forbidden i)
    (hPlace : ∀ j ∈ all, ∀ F : Triple G, (∀ i, forbidden i ⊆ F i) → tripleSize F ≤ budget →
      ∃ E : Triple G, (∀ i, E i ⊆ ambient i \ F i) ∧ tripleSize E ≤ cost j ∧
        PerfectZeroSumMatching E ∧ PerfectZeroSumMatching (fun i => E i ∪ block j i))
    (hPartition : ∀ S : Triple G, BalancedZero S → (∀ i, S i ⊆ R i) →
      ∃ selected ⊆ all, (∀ i, Set.PairwiseDisjoint (selected : Set J) (fun j => block j i)) ∧
        tripleUnion selected block = (fun i => Aux i ∪ S i)) :
    ∃ Abs : Triple G, (∀ i, Abs i ⊆ ambient i \ R i) ∧
      tripleSize Abs ≤ (∑ j ∈ all, cost j) + tripleSize Aux ∧
      ∀ S : Triple G, BalancedZero S → (∀ i, S i ⊆ R i) →
        PerfectZeroSumMatching (fun i => Abs i ∪ S i) := by
  classical
  obtain ⟨new,hAmbient,hSeparate,hAlone,hWith,hCost⟩ :=
    pack_block_matchings all ambient forbidden block cost budget hBudget hPlace
  let placed (j : J) (i : Fin 3) := if j ∈ all then new j i else ∅
  have hSame (j : J) (hj : j ∈ all) : placed j = new j := by
    funext i
    exact ite_eq_left hj
  have hUnion : tripleUnion all placed = tripleUnion all new := by
    funext i
    exact biUnion_congr rfl (fun j hj => congrFun (hSame j hj) i)
  have hFresh (i : Fin 3) (j k : J) : Disjoint (placed j i) (block k i) := by
    by_cases hj : j ∈ all
    · rw [hSame j hj]
      apply disjoint_left.mpr
      intro x hx hb
      exact (mem_sdiff.mp (hAmbient j hj i hx)).2 (hBlocks k i hb)
    · simp [placed,hj]
  have hAbsorb := absorber_from_block_partitions all Aux R block placed
    (fun j hj => by rw [hSame j hj]; exact hAlone j hj)
    (fun j hj => by simpa only [hSame j hj] using hWith j hj)
    (fun i j hj k hk hne => by
      change Disjoint (placed j i) (placed k i)
      rw [hSame j hj,hSame k hk]
      exact hSeparate i hj hk hne)
    hFresh hPartition
  rw [hUnion] at hAbsorb
  refine ⟨(fun i => tripleUnion all new i ∪ Aux i),?_,?_,hAbsorb⟩
  · intro i x hx
    rcases mem_union.mp hx with hNew | hAux'
    · obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hNew
      obtain ⟨hA,hF⟩ := mem_sdiff.mp (hAmbient j hj i hx)
      exact mem_sdiff.mpr ⟨hA,fun hr => hF (hR i hr)⟩
    · exact hAux i hAux'
  · exact (tripleSize_union_le _ _).trans (Nat.add_le_add_right hCost _)

end HarmoniousTrees.CompactDense
