module

public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Partition occurrences of each digit into batches and choose fresh opposite
provider pairs while respecting the exclusions for each batch. -/

namespace HarmoniousTrees.Compact

open scoped BigOperators

variable {R D P : Type*} [DecidableEq R] [DecidableEq D] [DecidableEq P]

private structure Chunks (s : Finset R) (capacity : ℕ) where
  blocks : Finset (Finset R)
  nonempty : ∀ block ∈ blocks, block.Nonempty
  small : ∀ block ∈ blocks, block.card ≤ capacity
  cover : blocks.biUnion id = s
  disjoint : (↑blocks : Set (Finset R)).PairwiseDisjoint id
  count : capacity * blocks.card ≤ s.card + (capacity - 1)

private theorem Chunks.block_subset {s : Finset R} {capacity : ℕ} (chunks : Chunks s capacity)
    {block : Finset R} (h : block ∈ chunks.blocks) : block ⊆ s := by
  intro r hr
  rw [← chunks.cover]
  exact Finset.mem_biUnion.mpr ⟨block, h, hr⟩

private theorem exists_chunks {capacity : ℕ} (hCapacity : 0 < capacity) (s : Finset R) :
    Nonempty (Chunks s capacity) := by
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hEmpty : s = ∅
    · subst s
      exact ⟨⟨∅, by simp, by simp, by simp, by simp, by simp⟩⟩
    by_cases hSmall : s.card ≤ capacity
    · have hn := Finset.nonempty_iff_ne_empty.mpr hEmpty
      refine ⟨⟨{s}, ?_, ?_, by simp, ?_, ?_⟩⟩
      · simpa using hn
      · simpa using hSmall
      · intro a ha b hb hne
        have he₁ : a = s := Finset.mem_singleton.mp ha
        have he₂ : b = s := Finset.mem_singleton.mp hb
        exact (hne (he₁.trans he₂.symm)).elim
      · simp only [Finset.card_singleton, mul_one]
        have hp := hn.card_pos
        omega
    obtain ⟨first, hFirst, hCount⟩ := Finset.exists_subset_card_eq (show capacity ≤ s.card by omega)
    let rest := s \ first
    have hRestCount : rest.card + capacity = s.card := by
      rw [← hCount]
      exact Finset.card_sdiff_add_card_eq_card hFirst
    have hRest : rest ⊂ s :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun h => by rw [h] at hRestCount; omega⟩
    obtain ⟨tail⟩ := ih rest hRest
    have hFirstNE : first.Nonempty := Finset.card_pos.mp (by omega)
    have hAvoid {block : Finset R} (h : block ∈ tail.blocks) : Disjoint first block := by
      apply Finset.disjoint_left.mpr
      intro r hr hBlock
      exact (Finset.mem_sdiff.mp (tail.block_subset h hBlock)).2 hr
    have hFresh : first ∉ tail.blocks := by
      intro h
      obtain ⟨r, hr⟩ := hFirstNE
      exact Finset.disjoint_left.mp (hAvoid h) hr hr
    refine ⟨⟨insert first tail.blocks, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro block hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hFirstNE
      · exact tail.nonempty block hb
    · intro block hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hCount.le
      · exact tail.small block hb
    · rw [Finset.biUnion_insert, tail.cover]
      ext r
      simp only [id_eq, rest, Finset.mem_union, Finset.mem_sdiff]
      have hSub : r ∈ first → r ∈ s := fun hr => hFirst hr
      tauto
    · intro a ha b hb hne
      rcases Finset.mem_insert.mp ha with rfl | ha <;> rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (hne rfl).elim
      · exact hAvoid hb
      · exact (hAvoid ha).symm
      · exact tail.disjoint ha hb hne
    · rw [Finset.card_insert_of_notMem hFresh, Nat.mul_succ]
      have ht := tail.count
      omega

structure DigitBatches (requests : Finset R) (digit : R → D) (capacity : ℕ) where
  batches : Finset (Σ _ : D, Finset R)
  nonempty : ∀ batch ∈ batches, batch.2.Nonempty
  small : ∀ batch ∈ batches, batch.2.card ≤ capacity
  labelled : ∀ batch ∈ batches, ∀ r ∈ batch.2, r ∈ requests ∧ digit r = batch.1
  unique : ∀ r ∈ requests, ∃! batch, batch ∈ batches ∧ r ∈ batch.2
  count : capacity * batches.card ≤ requests.card + (requests.image digit).card * (capacity - 1)

/-- Fill batches of one digit separately, losing at most one partially full
batch per digit. Every request is assigned exactly once. -/
theorem exists_digit_batches (requests : Finset R) (digit : R → D) {capacity : ℕ}
    (hCapacity : 0 < capacity) : Nonempty (DigitBatches requests digit capacity) := by
  classical
  let keys := requests.image digit
  let fibre (d : D) := requests.filter (fun r => digit r = d)
  let chunks (d : D) := Classical.choice (exists_chunks hCapacity (fibre d))
  let batches := keys.sigma (fun d => (chunks d).blocks)
  refine ⟨⟨batches, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro block hb
    exact (chunks block.1).nonempty _ (Finset.mem_sigma.mp hb).2
  · intro block hb
    exact (chunks block.1).small _ (Finset.mem_sigma.mp hb).2
  · intro block hb r hr
    exact Finset.mem_filter.mp ((chunks block.1).block_subset (Finset.mem_sigma.mp hb).2 hr)
  · intro r hr
    have hKey : digit r ∈ keys := Finset.mem_image_of_mem _ hr
    have hFibre : r ∈ fibre (digit r) := Finset.mem_filter.mpr ⟨hr, rfl⟩
    rw [← (chunks (digit r)).cover] at hFibre
    obtain ⟨block, hb, hIn⟩ := Finset.mem_biUnion.mp hFibre
    refine ⟨⟨digit r, block⟩, ⟨Finset.mem_sigma.mpr ⟨hKey, hb⟩, hIn⟩, ?_⟩
    rintro ⟨d, other⟩ ⟨hOther, hR⟩
    have hOtherMem := (Finset.mem_sigma.mp hOther).2
    have he : digit r = d := (Finset.mem_filter.mp ((chunks d).block_subset hOtherMem hR)).2
    subst d
    by_contra hn
    have hNe : other ≠ block := fun h => hn (by rw [h])
    exact Finset.disjoint_left.mp ((chunks (digit r)).disjoint hOtherMem hb hNe) hR hIn
  · change capacity * (keys.sigma _).card ≤ requests.card + keys.card * (capacity - 1)
    rw [Finset.card_sigma, Finset.mul_sum]
    calc
      _ ≤ ∑ d ∈ keys, ((fibre d).card + (capacity - 1)) :=
        Finset.sum_le_sum (fun d _ => (chunks d).count)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const_nat (m := capacity - 1) (fun _ _ => rfl)]
        congr 1
        change (∑ d ∈ keys, (requests.filter fun r => digit r = d).card) = requests.card
        rw [Finset.sum_card_fiberwise_eq_card_filter requests keys digit]
        have hEq : requests.filter (fun r => digit r ∈ keys) = requests := by
          ext r
          exact Finset.mem_filter.trans (and_iff_left_of_imp fun hr => Finset.mem_image_of_mem _ hr)
        rw [hEq]

/-- Select two unused provider pairs for each batch. All pairs chosen for a
batch avoid its forbidden set and all pairs chosen for other batches. -/
theorem exists_two_providers_per_batch (batches : Finset R) (providers : Finset P)
    (blocked : R → Finset P) {bound : ℕ} (hBlocked : ∀ a ∈ batches, (blocked a).card ≤ bound)
    (hBudget : 2 * batches.card + bound ≤ providers.card) :
    ∃ allocation : R → Finset P,
      (∀ a ∈ batches, allocation a ⊆ providers \ blocked a ∧ (allocation a).card = 2) ∧
      (↑batches : Set R).PairwiseDisjoint allocation := by
  induction batches using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp, by simp⟩
  | @insert a batches hFresh ih =>
    have hOldBudget : 2 * batches.card + bound ≤ providers.card := by
      rw [Finset.card_insert_of_notMem hFresh] at hBudget
      omega
    obtain ⟨prior, hPrior, hDisjoint⟩ := ih
      (fun b hb => hBlocked b (Finset.mem_insert_of_mem hb)) hOldBudget
    let used := batches.biUnion prior
    let unavailable := used ∪ blocked a
    have hUsed : used.card ≤ 2 * batches.card := calc
      _ ≤ ∑ b ∈ batches, (prior b).card := Finset.card_biUnion_le
      _ = _ := by
        rw [Finset.sum_const_nat (fun b hb => (hPrior b hb).2), mul_comm]
    have hUnavailable : unavailable.card ≤ 2 * batches.card + bound :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add hUsed (hBlocked _ (Finset.mem_insert_self _ _)))
    have hEnough : 2 ≤ (providers \ unavailable).card := by
      have h := Finset.card_le_card_sdiff_add_card (s := providers) (t := unavailable)
      rw [Finset.card_insert_of_notMem hFresh] at hBudget
      omega
    obtain ⟨chosen, hChosen, hCard⟩ := Finset.exists_subset_card_eq hEnough
    let result := Function.update prior a chosen
    refine ⟨result, ?_, ?_⟩
    · intro b hb
      rcases Finset.mem_insert.mp hb with he | hb
      · rw [show result b = chosen by simp [result, he]]
        exact ⟨fun x hx => by
          obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp (hChosen hx)
          exact Finset.mem_sdiff.mpr ⟨hp, fun hc => hn (Finset.mem_union_right _ (he ▸ hc))⟩, hCard⟩
      · simpa only [result, Function.update_of_ne (show b ≠ a from fun h => hFresh (h ▸ hb))] using hPrior b hb
    · have hNew (b : R) (hb : b ∈ batches) : Disjoint chosen (prior b) := by
        apply Finset.disjoint_left.mpr
        intro x hx hy
        have hn := (Finset.mem_sdiff.mp (hChosen hx)).2
        exact hn (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨b, hb, hy⟩))
      intro b hb c hc hne
      change b ∈ insert a batches at hb
      change c ∈ insert a batches at hc
      change Disjoint (result b) (result c)
      rcases Finset.mem_insert.mp hb with eb | hb <;> rcases Finset.mem_insert.mp hc with ec | hc
      · exact (hne (eb.trans ec.symm)).elim
      · rw [show result b = chosen by simp [result, eb]]
        have hca : c ≠ a := fun h => hFresh (h ▸ hc)
        simpa only [result, Function.update_of_ne hca] using hNew c hc
      · rw [show result c = chosen by simp [result, ec]]
        have hba : b ≠ a := fun h => hFresh (h ▸ hb)
        simpa only [result, Function.update_of_ne hba] using (hNew b hb).symm
      · have hba : b ≠ a := fun h => hFresh (h ▸ hb)
        have hca : c ≠ a := fun h => hFresh (h ▸ hc)
        simpa only [result, Function.update_of_ne hba, Function.update_of_ne hca] using hDisjoint hb hc hne

/-- The unused provider pairs split into two-pair batches when the original
provider set has even size. These batches can be assigned the dummy digit. -/
theorem pair_unused_providers (batches : Finset R) (providers : Finset P) (allocation : R → Finset P)
    (hEven : providers.card % 2 = 0)
    (hAssigned : ∀ b ∈ batches, allocation b ⊆ providers ∧ (allocation b).card = 2)
    (hDisjoint : (↑batches : Set R).PairwiseDisjoint allocation) :
    ∃ unusedBatches : Finset (Finset P), (∀ b ∈ unusedBatches, b.card = 2) ∧
      (↑unusedBatches : Set (Finset P)).PairwiseDisjoint id ∧
      unusedBatches.biUnion id = providers \ batches.biUnion allocation := by
  let used := batches.biUnion allocation
  let unused := providers \ used
  have hUsed : used ⊆ providers := by
    intro p hp
    obtain ⟨b, hb, h⟩ := Finset.mem_biUnion.mp hp
    exact (hAssigned b hb).1 h
  have hTwo : used.card = 2 * batches.card := by
    rw [show used = batches.biUnion allocation from rfl, Finset.card_biUnion hDisjoint]
    rw [Finset.sum_const_nat (fun b hb => (hAssigned b hb).2), Nat.mul_comm]
  have hSize : unused.card + used.card = providers.card := Finset.card_sdiff_add_card_eq_card hUsed
  have hUnused : unused.card % 2 = 0 := by omega
  obtain ⟨chunk⟩ := exists_chunks (show 0 < 2 by decide) unused
  have hMax : 2 * chunk.blocks.card ≤ unused.card := by
    have hCount := chunk.count
    omega
  have hTotal : ∑ b ∈ chunk.blocks, b.card = unused.card := by
    exact (Finset.card_biUnion chunk.disjoint).symm.trans (congrArg Finset.card chunk.cover)
  refine ⟨chunk.blocks, ?_, chunk.disjoint, chunk.cover⟩
  intro b hb
  have hSmall := chunk.small b hb
  by_contra hne
  have hSome := (chunk.nonempty b hb).card_pos
  have hOne : b.card = 1 := by omega
  have hRest : ∑ a ∈ chunk.blocks.erase b, a.card ≤ 2 * (chunk.blocks.erase b).card := calc
    _ ≤ ∑ _a ∈ chunk.blocks.erase b, 2 := Finset.sum_le_sum (fun a ha => chunk.small a (Finset.mem_of_mem_erase ha))
    _ = _ := by simp [Nat.mul_comm]
  have hCount := Finset.card_erase_add_one hb
  have hTotal' : (∑ a ∈ chunk.blocks.erase b, a.card) + 1 = unused.card := by
    rw [← hOne, Finset.sum_erase_add _ _ hb, hTotal]
  omega

omit [DecidableEq R] in
/-- A request has at most two relevant starting children. If each child
rules out at most `limit` provider pairs, each batch rules out at most twice
its capacity times that limit. -/
theorem batch_exclusions_count {V : Type*} [DecidableEq V] (batch : Finset R)
    (starts : R → Finset V) (exclude : V → Finset P) {capacity limit : ℕ}
    (hBatch : batch.card ≤ capacity) (hStarts : ∀ r ∈ batch, (starts r).card ≤ 2)
    (hExclude : ∀ r ∈ batch, ∀ x ∈ starts r, (exclude x).card ≤ limit) :
    (batch.biUnion (fun r => (starts r).biUnion exclude)).card ≤ 2 * capacity * limit := by
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _r ∈ batch, 2 * limit := by
      apply Finset.sum_le_sum
      intro r hr
      apply Finset.card_biUnion_le.trans
      calc
        _ ≤ ∑ _x ∈ starts r, limit := Finset.sum_le_sum (hExclude r hr)
        _ ≤ _ := by
          rw [Finset.sum_const_nat (m := limit) (fun _ _ => rfl)]
          exact Nat.mul_le_mul_right _ (hStarts r hr)
    _ ≤ _ := by
      rw [Finset.sum_const_nat (m := 2 * limit) (fun _ _ => rfl)]
      calc
        _ ≤ capacity * (2 * limit) := Nat.mul_le_mul_right _ hBatch
        _ = _ := by ring

end HarmoniousTrees.Compact
