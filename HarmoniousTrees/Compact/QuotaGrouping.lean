module

public import HarmoniousTrees.Compact.QuotaRotations

@[expose] public section

/-! Group remaining leaves by their nonzero integer shifts. -/

namespace HarmoniousTrees.Compact

open scoped BigOperators

noncomputable def shiftQuotas (xs : List ℤ) : NegativeQuotas :=
  ((xs.toFinset.filter (· < 0)).toList.map (fun x => (x.natAbs,xs.count x)))

theorem shiftQuotas_positive (xs : List ℤ) : ∀ q ∈ shiftQuotas xs, 0 < q.1 := by
  intro q hq
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
  exact Int.natAbs_pos.mpr (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2.ne

theorem shiftQuotas_bounds {B : ℕ} (xs : List ℤ)
    (hShifts : ∀ x ∈ xs, x = (B : ℤ) ∨ (-(B : ℤ) < x ∧ x < 0)) :
    (∀ q ∈ shiftQuotas xs, q.1 ≤ B) ∧ (shiftQuotas xs).length ≤ B := by
  have hSub : xs.toFinset.filter (· < 0) ⊆ Finset.Ico (-(B : ℤ)) 0 := by
    intro x hx
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hx
    rcases hShifts x (List.mem_toFinset.mp hm) with rfl | ⟨h₁,h₂⟩
    · omega
    · exact Finset.mem_Ico.mpr ⟨h₁.le,h₂⟩
  refine ⟨?_,?_⟩
  · intro q hq
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp (hSub (Finset.mem_toList.mp hx))
    omega
  · have h := Finset.card_le_card hSub
    simp only [shiftQuotas,List.length_map,Finset.length_toList]
    exact h.trans (by rw [Int.card_Ico]; simp)

private theorem coe_negativeShifts (quotas : NegativeQuotas) :
    (negativeShifts quotas : Multiset ℤ) =
      (quotas.map (fun q => Multiset.replicate q.2 (-(q.1 : ℤ)))).sum := by
  induction quotas with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨a,j⟩ := q
    change ((List.replicate j (-(a : ℤ)) ++ negativeShifts qs : List ℤ) : Multiset ℤ) = _
    rw [← Multiset.coe_add,Multiset.coe_replicate,ih]
    rfl

theorem shiftQuotas_perm {B : ℕ} (hB : 0 < B) (xs : List ℤ)
    (hShifts : ∀ x ∈ xs, x = (B : ℤ) ∨ x < 0) :
    (quotaShifts B (xs.count (B : ℤ)) (shiftQuotas xs)).Perm xs := by
  classical
  let neg := xs.toFinset.filter (· < 0)
  have hN (x) (hx : x ∈ neg) : -(x.natAbs : ℤ) = x :=
    Int.eq_neg_natAbs_of_nonpos (Finset.mem_filter.mp hx).2.le |>.symm
  have hNeg : (negativeShifts (shiftQuotas xs) : Multiset ℤ) =
      ∑ x ∈ neg, Multiset.replicate (xs.count x) x := by
    rw [coe_negativeShifts]
    change ((neg.toList.map (fun x => (x.natAbs,xs.count x))).map
      (fun q => Multiset.replicate q.2 (-(q.1 : ℤ)))).sum = _
    rw [List.map_map,Finset.sum_map_toList]
    exact Finset.sum_congr rfl (fun x hx => by simp only [Function.comp_apply,hN x hx])
  have hNotB : (B : ℤ) ∉ neg := fun h => (not_lt_of_ge (by positivity)) (Finset.mem_filter.mp h).2
  have hSubset : xs.toFinset ⊆ insert (B : ℤ) neg := by
    intro x hx
    rcases hShifts x (List.mem_toFinset.mp hx) with rfl | hn
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx,hn⟩)
  have hFull : ∑ x ∈ insert (B : ℤ) neg, Multiset.replicate (xs.count x) x = (xs : Multiset ℤ) := by
    rw [← Finset.sum_subset hSubset (fun x _ hx => ?_)]
    · simpa [Multiset.nsmul_singleton] using Multiset.toFinset_sum_count_nsmul_eq (xs : Multiset ℤ)
    · have hx' : x ∉ xs := fun h => hx (List.mem_toFinset.mpr h)
      rw [List.count_eq_zero_of_not_mem hx',Multiset.replicate_zero]
  apply Multiset.coe_eq_coe.mp
  change ((List.replicate (xs.count (B : ℤ)) (B : ℤ) ++ negativeShifts (shiftQuotas xs) :
    List ℤ) : Multiset ℤ) = _
  rw [← Multiset.coe_add,Multiset.coe_replicate,hNeg]
  rw [Finset.sum_insert hNotB] at hFull
  exact hFull

private theorem remainderNeg_budget (B : ℕ) (quotas : NegativeQuotas)
    (hB : 0 < B) (hBound : ∀ q ∈ quotas, q.1 ≤ B) :
    -((B : ℤ)^2) * (quotas.length : ℤ) ≤ (remainderNeg B quotas).sum := by
  induction quotas with
  | nil => simp [remainderNeg]
  | cons q qs ih =>
    obtain ⟨a,c⟩ := q
    have ha := hBound (a,c) List.mem_cons_self
    change a ≤ B at ha
    have hTail := ih (fun q hq => hBound _ (List.mem_cons_of_mem _ hq))
    have hHead : -((B : ℤ)^2) ≤ ((c%B : ℕ) : ℤ) * (-(a : ℤ)) := by
      have h₁ : (a : ℤ) ≤ B := by exact_mod_cast ha
      have h₂ : ((c%B : ℕ) : ℤ) ≤ B := by exact_mod_cast (Nat.mod_lt c hB).le
      have h₃ := mul_le_mul h₂ h₁ (by positivity : 0 ≤ (a : ℤ)) (by positivity : 0 ≤ (B : ℤ))
      nlinarith
    change _ ≤ (List.replicate (c % B) (-(a : ℤ)) ++ remainderNeg B qs).sum
    simp only [List.sum_append,List.sum_replicate,nsmul_eq_mul,List.length_cons,Nat.cast_succ]
    nlinarith

theorem quota_leftover_budget {B qPos : ℕ} (hB : 0 < B) (quotas : NegativeQuotas)
    (hQuotas : ∀ q ∈ quotas, 0 < q.1) (hBound : ∀ q ∈ quotas, q.1 ≤ B)
    (hLength : quotas.length ≤ B) (hT : 0 < (quotaShifts B qPos quotas).sum) :
    (B : ℤ) * ((qPos - reservedPos B quotas : ℕ) : ℤ) ≤
      (quotaShifts B qPos quotas).sum + (B : ℤ)^3 := by
  have hEq := quota_remainder_sum B qPos quotas
  have hNonpos := remainderNeg_sum_nonpos B quotas hQuotas
  have hRes : reservedPos B quotas ≤ qPos := by
    by_contra! h
    have h' := mul_neg_of_neg_of_pos (show (qPos : ℤ) - (reservedPos B quotas : ℤ) < 0 by omega)
      (show (0 : ℤ) < B by exact_mod_cast hB)
    linarith
  have hL := remainderNeg_budget B quotas hB hBound
  have hLength' : (quotas.length : ℤ) ≤ B := by exact_mod_cast hLength
  have hPower := mul_le_mul_of_nonneg_left hLength' (sq_nonneg (B : ℤ))
  rw [Nat.cast_sub hRes]
  nlinarith

end HarmoniousTrees.Compact
