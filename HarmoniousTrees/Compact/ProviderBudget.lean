module

public import HarmoniousTrees.Compact.ProviderBatches

@[expose] public section

/-! The concrete two digits and provider counts in the compact reservoir. -/

namespace HarmoniousTrees.Compact

def positiveDigit (Q M d : ℕ) : ℤ := (4 * Q + M * (d / M) : ℕ)

def negativeDigit (Q M d : ℕ) : ℤ := (d : ℤ) - positiveDigit Q M d

theorem negativeDigit_eq (Q M d : ℕ) : negativeDigit Q M d = (d % M : ℕ) - (4 * Q : ℕ) := by
  have h := Int.mul_ediv_add_emod (d : ℤ) (M : ℤ)
  unfold negativeDigit positiveDigit
  push_cast
  omega

theorem digit_bounds {Q M d : ℕ} (hM : 0 < M) (hMQ : M ≤ Q) (hd : d ≤ 2 * Q) :
    4 * (Q : ℤ) ≤ positiveDigit Q M d ∧ positiveDigit Q M d ≤ 6 * (Q : ℤ) ∧
    -(4 * (Q : ℤ)) ≤ negativeDigit Q M d ∧ negativeDigit Q M d < -(3 * (Q : ℤ)) := by
  have hDiv := Nat.div_add_mod d M
  have hRem := Nat.mod_lt d hM
  have hPos : 4 * Q ≤ 4 * Q + M * (d / M) := by omega
  have hPosU : 4 * Q + M * (d / M) ≤ 6 * Q := by omega
  have hRemZ : ((d % M : ℕ) : ℤ) < M := by exact_mod_cast hRem
  have hMQZ : (M : ℤ) ≤ Q := by exact_mod_cast hMQ
  rw [negativeDigit_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold positiveDigit
    exact_mod_cast hPos
  · unfold positiveDigit
    exact_mod_cast hPosU
  · push_cast
    omega
  · push_cast
    omega

def digitSet (Q M maxShift : ℕ) : Finset ℤ :=
  ((Finset.range (maxShift / M + 1)).image (fun i : ℕ => ((4 * Q + M * i : ℕ) : ℤ))) ∪
    ((Finset.range M).image (fun i : ℕ => (i : ℤ) - (4 * Q : ℕ)))

theorem digitSet_card (Q M maxShift : ℕ) : (digitSet Q M maxShift).card ≤ maxShift / M + 1 + M := by
  unfold digitSet
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add
  · exact Finset.card_image_le.trans_eq (Finset.card_range _)
  · exact Finset.card_image_le.trans_eq (Finset.card_range _)

theorem digitSet_mem {Q M d maxShift : ℕ} (hM : 0 < M) (hd : d ≤ maxShift) :
    positiveDigit Q M d ∈ digitSet Q M maxShift ∧ negativeDigit Q M d ∈ digitSet Q M maxShift := by
  refine ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨d / M, ?_, rfl⟩),
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d % M, Finset.mem_range.mpr (Nat.mod_lt _ hM), ?_⟩)⟩
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hd))
  · exact (negativeDigit_eq Q M d).symm

def batchCapacity (B : ℕ) : ℕ := (B + 2) / 3

theorem batchCapacity_bounds {B : ℕ} (hB : 100 ≤ B) :
    B ≤ 3 * batchCapacity B ∧ 32 * batchCapacity B ≤ 11 * B ∧ batchCapacity B + 2 ≤ B := by
  unfold batchCapacity
  omega

private theorem exclusions_le {B m : ℕ} (hB : 100 ≤ B) :
    2 * batchCapacity B * (2 + 16 * m / B) ≤ 4 * batchCapacity B + 11 * m := by
  have hCap := (batchCapacity_bounds hB).2.1
  have hDiv : 16 * m / B * B ≤ 16 * m := Nat.div_mul_le_self _ _
  have hProd : (2 * batchCapacity B * (16 * m / B)) * B ≤ (11 * m) * B := calc
    _ = (2 * batchCapacity B) * (16 * m / B * B) := by ring
    _ ≤ (2 * batchCapacity B) * (16 * m) := Nat.mul_le_mul_left _ hDiv
    _ = (32 * batchCapacity B) * m := by ring
    _ ≤ (11 * B) * m := Nat.mul_le_mul_right _ hCap
    _ = _ := by ring
  have hFinal := Nat.le_of_mul_le_mul_right hProd (by omega : 0 < B)
  calc
    _ = 4 * batchCapacity B + 2 * batchCapacity B * (16 * m / B) := by ring
    _ ≤ _ := Nat.add_le_add_left hFinal _

private theorem per_batch_pairs {B I k digits batches : ℕ} (hB : 100 ≤ B)
    (hCount : batchCapacity B * batches ≤ 2 * (I + k) + digits * (batchCapacity B - 1)) :
    2 * batches ≤ 12 * (I / B) + 12 + 12 * k + 2 * digits := by
  have hCapacity := (batchCapacity_bounds hB).1
  have hSub : batchCapacity B * (batches - digits) ≤ 2 * (I + k) := by
    rw [Nat.mul_sub_left_distrib]
    have hTerm := Nat.mul_le_mul_left digits (Nat.sub_le (batchCapacity B) 1)
    rw [Nat.mul_comm digits (batchCapacity B)] at hTerm
    omega
  have hI : I ≤ B * (I / B + 1) := by
    have hDiv := Nat.div_add_mod I B
    have hRem := Nat.mod_lt I (by omega : 0 < B)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hK : k ≤ B * k := by simpa using Nat.mul_le_mul_right k (show 1 ≤ B by omega)
  have hMul : B * (2 * (batches - digits)) ≤ B * (12 * (I / B) + 12 + 12 * k) := calc
    _ ≤ (3 * batchCapacity B) * (2 * (batches - digits)) := Nat.mul_le_mul_right _ hCapacity
    _ = 6 * (batchCapacity B * (batches - digits)) := by ring
    _ ≤ 6 * (2 * (I + k)) := Nat.mul_le_mul_left _ hSub
    _ = 12 * (I + k) := by ring
    _ ≤ 12 * (B * (I / B + 1) + B * k) := Nat.mul_le_mul_left _ (Nat.add_le_add hI hK)
    _ = _ := by ring
  have hDifference := Nat.le_of_mul_le_mul_left hMul (show 0 < B by omega)
  omega

/-- The compact greedy budget. The slack comes from the sublinear number
of digit values and the fixed parameters. -/
theorem compact_provider_budget {B I k digits batches : ℕ} (hB : 100 ≤ B)
    (hCount : batchCapacity B * batches ≤ 2 * (I + k) + digits * (batchCapacity B - 1))
    (hMargin : 12 + 12 * k + 2 * digits + 4 * batchCapacity B ≤ I / B) :
    2 * batches + 2 * batchCapacity B * (2 + 16 * (I / B) / B) ≤ 24 * (I / B) := by
  have hBatches := per_batch_pairs hB hCount
  have hExclude := exclusions_le (m := I / B) hB
  omega

end HarmoniousTrees.Compact
