module

public import HarmoniousTrees.Compact.ProviderBudget

@[expose] public section

/-! The concrete greedy assignment of two opposite provider pairs per
two-digit batch, with enough reserved leaf copies for each pair. -/

namespace HarmoniousTrees.Compact

variable {R V P : Type*} [DecidableEq R] [DecidableEq V] [DecidableEq P]

def digitOccurrence (Q M : ℕ) (shift : R → ℕ) (occurrence : R × Bool) : ℤ :=
  if occurrence.2 then positiveDigit Q M (shift occurrence.1) else negativeDigit Q M (shift occurrence.1)

def occurrences (requests : Finset R) : Finset (R × Bool) := requests ×ˢ Finset.univ

def batchBlockedPairs (starts : R → Finset V) (exclude : V → Finset P)
    (batch : Σ _ : ℤ, Finset (R × Bool)) : Finset P :=
  batch.2.biUnion (fun r => (starts r.1).biUnion exclude)

structure ProviderAllocation (requests : Finset R) (shift : R → ℕ) (B Q M : ℕ)
    (providers : Finset P) (starts : R → Finset V) (exclude : V → Finset P) where
  plan : DigitBatches (occurrences requests) (digitOccurrence Q M shift) (batchCapacity B)
  pairs : (Σ _ : ℤ, Finset (R × Bool)) → Finset P
  pairSpec : ∀ batch ∈ plan.batches, pairs batch ⊆ providers \ batchBlockedPairs starts exclude batch ∧
    (pairs batch).card = 2
  disjoint : (↑plan.batches : Set (Σ _ : ℤ, Finset (R × Bool))).PairwiseDisjoint pairs
  leaves_enough : ∀ batch ∈ plan.batches, batch.2.card + 2 ≤ B

omit [DecidableEq R] [DecidableEq V] in
/-- Each request uses both its digits. The total number of batches and the
local provider exclusions fit into the available `24m` opposite pairs. -/
theorem exists_provider_allocation (requests : Finset R) (shift : R → ℕ)
    (providers : Finset P) (starts : R → Finset V) (exclude : V → Finset P) {B I k Q M : ℕ}
    (hB : 100 ≤ B) (hM : 0 < M) (hRequestCount : requests.card ≤ I + k)
    (hShift : ∀ r ∈ requests, shift r ≤ 2 * Q)
    (hProviderCount : 24 * (I / B) ≤ providers.card)
    (hStarts : ∀ r ∈ requests, (starts r).card ≤ 2)
    (hExclude : ∀ r ∈ requests, ∀ x ∈ starts r, (exclude x).card ≤ 2 + 16 * (I / B) / B)
    (hMargin : 12 + 12 * k + 2 * (2 * Q / M + 1 + M) + 4 * batchCapacity B ≤ I / B) :
    Nonempty (ProviderAllocation requests shift B Q M providers starts exclude) := by
  classical
  let key := digitOccurrence Q M shift
  let R₀ := occurrences requests
  let blocked := batchBlockedPairs starts exclude
  have hCapPos : 0 < batchCapacity B := by
    have h := (batchCapacity_bounds hB).1
    omega
  obtain ⟨plan⟩ := exists_digit_batches R₀ key hCapPos
  have hDigits : (R₀.image key).card ≤ 2 * Q / M + 1 + M := by
    apply LE.le.trans ?_ (digitSet_card Q M (2 * Q))
    apply Finset.card_le_card
    rintro d hd
    obtain ⟨⟨r, side⟩, hr, rfl⟩ := Finset.mem_image.mp hd
    have hr' := (Finset.mem_product.mp hr).1
    have hs := digitSet_mem (Q := Q) hM (hShift r hr')
    cases side
    · exact hs.2
    · exact hs.1
  have hOccurrences : R₀.card ≤ 2 * (I + k) := by
    simpa [R₀, occurrences, Finset.card_product, Nat.mul_comm] using Nat.mul_le_mul_left 2 hRequestCount
  have hCount : batchCapacity B * plan.batches.card ≤
      2 * (I + k) + (2 * Q / M + 1 + M) * (batchCapacity B - 1) :=
    plan.count.trans (Nat.add_le_add hOccurrences (Nat.mul_le_mul_right _ hDigits))
  have hBudget := (compact_provider_budget hB hCount hMargin).trans hProviderCount
  have hBlocked (batch : Σ _ : ℤ, Finset (R × Bool)) (hb : batch ∈ plan.batches) :
      (blocked batch).card ≤ 2 * batchCapacity B * (2 + 16 * (I / B) / B) := by
    have hOrig (r : R × Bool) (hr : r ∈ batch.2) : r.1 ∈ requests :=
      (Finset.mem_product.mp (plan.labelled batch hb r hr).1).1
    exact batch_exclusions_count batch.2 (fun r => starts r.1) exclude (plan.small batch hb)
      (fun r hr => hStarts r.1 (hOrig r hr)) (fun r hr => hExclude r.1 (hOrig r hr))
  obtain ⟨pairs, hPairs, hDisjoint⟩ := exists_two_providers_per_batch plan.batches providers blocked hBlocked hBudget
  refine ⟨⟨plan, pairs, hPairs, hDisjoint, fun b hb => ?_⟩⟩
  exact (Nat.add_le_add_right (plan.small b hb) 2).trans (batchCapacity_bounds hB).2.2

end HarmoniousTrees.Compact
