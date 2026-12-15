module

public import HarmoniousTrees.Compact.ResidualRotations
public import Mathlib.Data.Multiset.Replicate

@[expose] public section

/-! Split the exact leaf quotas into full rotations and residual shifts. -/

namespace HarmoniousTrees.Compact

open IntegerRoutes

def rotationBlockShifts (B : ℕ) (blocks : List ℕ) : List ℤ :=
  (blocks.map (fun a => rotationShifts a B)).flatten

theorem rotationBlockShifts_append (B : ℕ) (as bs : List ℕ) :
    rotationBlockShifts B (as ++ bs) = rotationBlockShifts B as ++ rotationBlockShifts B bs := by
  simp [rotationBlockShifts]

def full_rotation_blocks (origin : ℤ) (B : ℕ) (blocks : List ℕ) :
    BalancedBlock origin ((rotationBlockShifts B blocks).length : ℤ) (rotationBlockShifts B blocks) := by
  induction blocks generalizing origin with
  | nil => exact BalancedBlock.empty origin
  | cons a tail ih =>
    have hLen : ((rotationShifts a B).length : ℤ) = (a : ℤ) + B := by simp [rotationShifts]
    have hRest := ih (origin + ((a : ℤ) + B))
    have hShifts : rotationBlockShifts B (a :: tail) =
        rotationShifts a B ++ rotationBlockShifts B tail := rfl
    rw [hShifts,List.length_append,Nat.cast_add,hLen]
    exact (exact_rotation origin a B).append hRest (by positivity) (by positivity)

theorem rotationBlockShifts_sum (B : ℕ) (blocks : List ℕ) :
    (rotationBlockShifts B blocks).sum = 0 := by
  induction blocks with
  | nil => rfl
  | cons a blocks ih =>
    change (rotationShifts a B ++ rotationBlockShifts B blocks).sum = _
    simp [rotationShifts,ih]
    ring

namespace ResidualRotation

variable {X : Finset ℤ} {z lo hi : ℤ} {xs ys : List ℤ}

def permuteShifts (P : ResidualRotation X z lo hi xs) (h : xs.Perm ys) :
    ResidualRotation X z lo hi ys :=
  { arrows := P.arrows
    below := P.below
    above := P.above
    below_nonnegative := P.below_nonnegative
    above_nonnegative := P.above_nonnegative
    shifts_perm := P.shifts_perm.trans h
    rows_nodup := P.rows_nodup
    columns_nodup := P.columns_nodup
    rows_fresh := P.rows_fresh
    columns_fresh := P.columns_fresh
    balanced := h.sum_eq ▸ P.balanced
    inside := P.inside }

def appendBalanced (P : ResidualRotation X z lo hi xs)
    (hBounds : ∀ x ∈ X, x ∈ Set.Icc lo hi)
    (hlo : lo ≤ hi) (hys : ys.sum = 0) {width : ℤ}
    (Y : BalancedBlock (hi + P.above + 1) width ys) (hWidth : 0 ≤ width) :
    ResidualRotation X z lo hi (xs ++ ys) := by
  have nodup {pick : ℤ × ℤ → ℤ} (hP : (P.arrows.map pick).Nodup) (hY : (Y.arrows.map pick).Nodup)
      (hp : ∀ e, pick e = e.1 ∨ pick e = e.2) :
      ((P.arrows ++ Y.arrows).map pick).Nodup := by
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨hP,hY,?_⟩
    intro a ha b hb
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hb
    have hE := P.inside e he
    have hF := Y.inside f hf
    have h1 : pick e ≤ hi+P.above := (hp e).elim (fun h => h.symm ▸ hE.1.2) (fun h => h.symm ▸ hE.2.2)
    have h2 : hi+P.above+1 ≤ pick f := (hp f).elim (fun h => h.symm ▸ hF.1.1) (fun h => h.symm ▸ hF.2.1)
    exact ne_of_lt (by omega)
  have hBelow := P.below_nonnegative
  have hAbove := P.above_nonnegative
  refine ⟨P.arrows ++ Y.arrows,P.below,P.above+width,hBelow,by omega, ?_,
    nodup P.rows_nodup Y.rows_nodup (fun _ => Or.inl rfl),
    nodup P.columns_nodup Y.columns_nodup (fun _ => Or.inr rfl),?_,?_,?_,?_⟩
  · rw [List.map_append]
    exact P.shifts_perm.append Y.shifts_perm
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact P.rows_fresh e h
    · intro hm
      have h₁ := (Y.inside e h).1.1
      have h₂ := (hBounds e.1 hm).2
      change hi+P.above+1 ≤ e.1 at h₁
      change e.1 ≤ hi at h₂
      omega
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact P.columns_fresh e h
    · intro hm
      have h₁ := (Y.inside e h).2.1
      have h₂ := (hBounds e.2 (Finset.mem_erase.mp hm).2).2
      change hi+P.above+1 ≤ e.2 at h₁
      change e.2 ≤ hi at h₂
      omega
  · rw [List.sum_append,hys,add_zero,List.map_append,List.map_append,← List.cons_append,← List.cons_append]
    exact P.balanced.append Y.balanced.symm
  · intro e he
    rcases List.mem_append.mp he with h | h
    · obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := P.inside e h
      exact ⟨⟨h₁,h₂.trans (by omega)⟩,⟨h₃,h₄.trans (by omega)⟩⟩
    · obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := Y.inside e h
      change hi+P.above+1 ≤ e.1 at h₁
      change e.1 < hi+P.above+1+width at h₂
      change hi+P.above+1 ≤ e.2 at h₃
      change e.2 < hi+P.above+1+width at h₄
      change (_ ≤ _ ∧ _ ≤ _) ∧ (_ ≤ _ ∧ _ ≤ _)
      omega

end ResidualRotation

abbrev NegativeQuotas := List (ℕ × ℕ)

def fullBlocks (B : ℕ) (quotas : NegativeQuotas) : List ℕ :=
  (quotas.map (fun (a,q) => List.replicate (q / B) a)).flatten

def reservedPos (B : ℕ) (quotas : NegativeQuotas) : ℕ :=
  (quotas.map (fun (a,q) => (q / B) * a)).sum

def negativeShifts (quotas : NegativeQuotas) : List ℤ :=
  (quotas.map (fun (a,q) => List.replicate q (-(a : ℤ)))).flatten

def remainderNeg (B : ℕ) (quotas : NegativeQuotas) : List ℤ :=
  (quotas.map (fun (a,q) => List.replicate (q % B) (-(a : ℤ)))).flatten

def quotaShifts (B qPos : ℕ) (quotas : NegativeQuotas) : List ℤ :=
  List.replicate qPos (B : ℤ) ++ negativeShifts quotas

private theorem full_per_type (B a c : ℕ) :
    (rotationBlockShifts B (List.replicate c a) : Multiset ℤ) =
      Multiset.replicate (c*a) (B : ℤ) + Multiset.replicate (c*B) (-(a : ℤ)) := by
  induction c with
  | zero => simp [rotationBlockShifts]
  | succ c ih =>
    change ((rotationShifts a B ++ rotationBlockShifts B (List.replicate c a) : List ℤ) : Multiset ℤ) = _
    rw [← Multiset.coe_add, ih]
    simp only [rotationShifts,← Multiset.coe_add,Multiset.coe_replicate,Nat.succ_mul,Multiset.replicate_add]
    ac_rfl

private theorem quota_split (B : ℕ) (quotas : NegativeQuotas) :
    (rotationBlockShifts B (fullBlocks B quotas) : Multiset ℤ) + (remainderNeg B quotas : Multiset ℤ) =
      Multiset.replicate (reservedPos B quotas) (B : ℤ) + (negativeShifts quotas : Multiset ℤ) := by
  induction quotas with
  | nil => simp [rotationBlockShifts,fullBlocks,reservedPos,negativeShifts,remainderNeg]
  | cons h quotas ih =>
    obtain ⟨a,q⟩ := h
    have hFull : fullBlocks B ((a,q) :: quotas) = List.replicate (q/B) a ++ fullBlocks B quotas := rfl
    have hNeg : negativeShifts ((a,q) :: quotas) = List.replicate q (-(a : ℤ)) ++ negativeShifts quotas := rfl
    have hRem : remainderNeg B ((a,q) :: quotas) = List.replicate (q%B) (-(a : ℤ)) ++ remainderNeg B quotas := rfl
    have hPos : reservedPos B ((a,q) :: quotas) = q/B*a + reservedPos B quotas := rfl
    have hq : q/B*B + q%B = q := by
      simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div q B
    rw [hFull,rotationBlockShifts_append,hNeg,hRem,hPos]
    simp only [← Multiset.coe_add,full_per_type,Multiset.coe_replicate]
    have hq' : Multiset.replicate q (-(a : ℤ)) =
        Multiset.replicate (q/B*B) (-(a : ℤ)) + Multiset.replicate (q%B) (-(a : ℤ)) := by
      rw [← Multiset.replicate_add,hq]
    rw [Multiset.replicate_add (q/B*a),hq']
    calc
      _ = Multiset.replicate (q / B * a) (B : ℤ) +
          Multiset.replicate (q / B * B) (-(a : ℤ)) + Multiset.replicate (q % B) (-(a : ℤ)) +
          ((rotationBlockShifts B (fullBlocks B quotas) : Multiset ℤ) + (remainderNeg B quotas : Multiset ℤ)) := by
        ac_rfl
      _ = _ := by rw [ih]; ac_rfl

private theorem remainder_property (B : ℕ) (quotas : NegativeQuotas)
    (hQuotas : ∀ p ∈ quotas, 0 < p.1) : ∀ x ∈ remainderNeg B quotas, x < 0 := by
  intro x hx
  obtain ⟨part,hPart,hx⟩ := List.mem_flatten.mp hx
  obtain ⟨⟨a,q⟩,hp,rfl⟩ := List.mem_map.mp hPart
  have h := List.eq_of_mem_replicate hx
  have ha := hQuotas (a,q) hp
  change 0 < a at ha
  rw [h]
  exact neg_neg_of_pos (by exact_mod_cast ha)

theorem quota_remainder_sum (B qPos : ℕ) (quotas : NegativeQuotas) :
    (quotaShifts B qPos quotas).sum = ((qPos : ℤ) - (reservedPos B quotas : ℤ)) * (B : ℤ) +
      (remainderNeg B quotas).sum := by
  have h := congrArg Multiset.sum (quota_split B quotas)
  rw [Multiset.sum_add,Multiset.sum_add,← Multiset.coe_replicate] at h
  change (rotationBlockShifts B (fullBlocks B quotas)).sum + (remainderNeg B quotas).sum =
    (List.replicate (reservedPos B quotas) (B : ℤ)).sum + (negativeShifts quotas).sum at h
  rw [rotationBlockShifts_sum _ _,zero_add,List.sum_replicate,nsmul_eq_mul] at h
  simp only [quotaShifts,List.sum_append,List.sum_replicate,nsmul_eq_mul]
  linarith [sub_mul (qPos : ℤ) (reservedPos B quotas : ℤ) (B : ℤ)]

theorem remainderNeg_sum_nonpos (B : ℕ) (quotas : NegativeQuotas)
    (hQuotas : ∀ p ∈ quotas, 0 < p.1) : (remainderNeg B quotas).sum ≤ 0 := by
  have helper (ys : List ℤ) (h : ∀ x ∈ ys, x ≤ 0) : ys.sum ≤ 0 := by
    induction ys with
    | nil => simp
    | cons x ys ih => exact add_nonpos (h _ List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))
  exact helper _ (fun x hx => (remainder_property B quotas hQuotas _ hx).le)

/-- The quota form of integer rotation completion, with the exact loss
of at most B-1 holes for each of the b leftover positive shifts. -/
theorem quota_rotations {X : Finset ℤ} {z lo hi : ℤ} {B qPos : ℕ}
    (hB : 0 < B) (hz : z ∈ X) (hBounds : ∀ x ∈ X, x ∈ Set.Icc lo hi)
    (hFall : ∀ j : ℕ, 0 < j → z - (j : ℤ) * (B : ℤ) ∉ X)
    (quotas : NegativeQuotas) (hQuotas : ∀ p ∈ quotas, 0 < p.1)
    (hGap : z - (quotaShifts B qPos quotas).sum < lo) :
    ∃ P : ResidualRotation X z lo hi (quotaShifts B qPos quotas),
      P.below + P.above ≤ ((quotaShifts B qPos quotas).length : ℤ) +
        ((B : ℤ) - 1) * ((qPos - reservedPos B quotas : ℕ) : ℤ) := by
  let full := rotationBlockShifts B (fullBlocks B quotas)
  let neg := remainderNeg B quotas
  let b := qPos - reservedPos B quotas
  let xs := List.replicate b (B : ℤ) ++ neg
  have hReserveSum := quota_remainder_sum B qPos quotas
  have hNeg := remainderNeg_sum_nonpos B quotas hQuotas
  have hLo := (hBounds z hz).1
  change lo ≤ z at hLo
  have hEnough : reservedPos B quotas ≤ qPos := by
    by_contra! hShort
    have hLt : (qPos : ℤ) < reservedPos B quotas := by exact_mod_cast hShort
    have hLess := mul_neg_of_neg_of_pos (show (qPos : ℤ) - (reservedPos B quotas : ℤ) < 0 by omega)
      (show (0 : ℤ) < B by exact_mod_cast hB)
    linarith
  have hPerm : (xs ++ full).Perm (quotaShifts B qPos quotas) := by
    apply Multiset.coe_eq_coe.mp
    change (Multiset.replicate b (B : ℤ) + (neg : Multiset ℤ)) + (full : Multiset ℤ) =
      Multiset.replicate qPos (B : ℤ) + (negativeShifts quotas : Multiset ℤ)
    calc
      _ = Multiset.replicate b (B : ℤ) + ((full : Multiset ℤ) + (neg : Multiset ℤ)) := by ac_rfl
      _ = _ := by
        rw [quota_split B quotas,← add_assoc,← Multiset.replicate_add]
        have h := Nat.sub_add_cancel hEnough
        change b + reservedPos B quotas = qPos at h
        rw [h]
  have hSum : xs.sum = (quotaShifts B qPos quotas).sum := by
    have h := hPerm.sum_eq
    rw [List.sum_append,show full.sum = 0 from rotationBlockShifts_sum _ _,add_zero] at h
    exact h
  have hxs : ∀ x ∈ xs, x = (B : ℤ) ∨ x < 0 := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact Or.inl (List.eq_of_mem_replicate h)
    · exact Or.inr (remainder_property B quotas hQuotas _ h)
  obtain ⟨R,hBudget⟩ := residual_rotations (show (0 : ℤ) < B by exact_mod_cast hB) hz hBounds hFall
    xs hxs (hSum.symm ▸ hGap)
  let blocks := full_rotation_blocks (hi + R.above + 1) B (fullBlocks B quotas)
  have hhi := (hBounds z hz).2
  change z ≤ hi at hhi
  let combined := R.appendBalanced hBounds (hLo.trans hhi) (rotationBlockShifts_sum B (fullBlocks B quotas))
    blocks (show 0 ≤ (full.length : ℤ) by positivity)
  let P := combined.permuteShifts hPerm
  refine ⟨P,?_⟩
  change R.below + (R.above + (full.length : ℤ)) ≤ _
  have hCount : xs.count (B : ℤ) = b := by
    simp only [xs,List.count_append,List.count_replicate_self]
    have h : (B : ℤ) ∉ neg := fun hm => (not_lt_of_ge (by positivity)) (remainder_property B quotas hQuotas _ hm)
    rw [List.count_eq_zero_of_not_mem h,add_zero]
  rw [hCount] at hBudget
  have hLength := hPerm.length_eq
  rw [List.length_append] at hLength
  have hLength' : (xs.length : ℤ) + (full.length : ℤ) = ((quotaShifts B qPos quotas).length : ℤ) := by
    exact_mod_cast hLength
  change _ ≤ _ + ((B : ℤ) - 1) * (b : ℤ)
  linarith

/-- All quotas and endpoints here satisfy the rotation hypotheses. The
unmodified residual walk nevertheless revisits its first new site. -/
theorem compact_written_walk_repeats :
    let X : Finset ℤ := {-2,-1,0,1,3}
    let shifts := quotaShifts 3 2 [(1,1),(2,1)]
    (-2 : ℤ) ∈ X ∧ (∀ j : ℕ, 0 < j → (-2 : ℤ) - (j : ℤ)*3 ∉ X) ∧
    (-2 : ℤ) - shifts.sum < -2 ∧
    (3 : ℤ) - (-2) + 1 - (X.card : ℤ) + (3 - 1) *
      ((2 - reservedPos 3 [(1,1),(2,1)] : ℕ) : ℤ) ≤ 5 ∧
    ¬ ((List.range (shifts.length+1)).map (fun i => -2 - prefixSum shifts i)).Nodup := by
  dsimp only
  refine ⟨by decide, ?_, by decide, by decide, by decide⟩
  intro j hj hMem
  simp only [Finset.mem_insert,Finset.mem_singleton] at hMem
  omega

end HarmoniousTrees.Compact
