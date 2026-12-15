module

public import HarmoniousTrees.TwoShift

@[expose] public section

/-! Pass from the integer two-hub flow to a cyclic flow by inserting the missing colour at its cut. -/

namespace HarmoniousTrees.TwoShift

variable {n : ℕ} [NeZero n]

/-- The representative of a residue in the half-open interval of length `n` ending at `cut`. -/
def representative (cut : ℤ) (x : ZMod n) : ℤ := ((x - (cut : ZMod n)).val : ℤ) + cut - n

theorem representative_mem (cut : ℤ) (x : ZMod n) :
    representative cut x ∈ Set.Ico (cut - n) cut := by
  have h : ((x - (cut : ZMod n)).val : ℤ) < (n : ℤ) := by exact_mod_cast (x - (cut : ZMod n)).val_lt
  have hNonneg : 0 ≤ ((x - (cut : ZMod n)).val : ℤ) := Int.natCast_nonneg _
  change _ ≤ _ ∧ _ < _
  unfold representative
  omega

@[simp] theorem cast_representative (cut : ℤ) (x : ZMod n) :
    (representative cut x : ZMod n) = x := by
  unfold representative
  push_cast
  simp

omit [NeZero n] in
private theorem cast_injOn_cut (cut : ℤ) :
    Set.InjOn (fun a : ℤ => (a : ZMod n)) (Set.Ico (cut - n) cut) := by
  intro a ha b hb he
  have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b n).mp he
  have hBound : |b - a| < (n : ℤ) := by
    obtain ⟨h₁, h₂⟩ := ha
    obtain ⟨h₃, h₄⟩ := hb
    exact abs_lt.mpr ⟨by omega, by omega⟩
  have hSmall : (b - a).natAbs < (n : ℤ).natAbs := by
    rw [← Int.natCast_natAbs, Int.ofNat_lt] at hBound
    simpa using hBound
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hSmall)).symm

theorem representative_intCast (cut a : ℤ) (ha : a ∈ Set.Ico (cut - n) cut) :
    representative cut (a : ZMod n) = a :=
  cast_injOn_cut cut (representative_mem cut _) ha (cast_representative _ _)

/-- Every residue is represented once in the interval ending at the cut. -/
def representativeEquiv (cut : ℤ) : ZMod n ≃ (Set.Ico (cut - n) cut : Set ℤ) where
  toFun x := ⟨representative cut x, representative_mem cut x⟩
  invFun a := (a.val : ZMod n)
  left_inv x := cast_representative cut x
  right_inv a := Subtype.ext (representative_intCast cut a.val a.property)

omit [NeZero n] in
theorem representative_at_cut (cut : ℤ) : representative cut (cut : ZMod n) = cut - n := by
  simp [representative]

theorem representative_before_cut (cut : ℤ) : representative cut ((cut : ZMod n) - 1) = cut - 1 := by
  have hn : (0 : ℕ) < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [← Int.cast_one, ← Int.cast_sub]
  exact representative_intCast _ _ ⟨by omega, by omega⟩

theorem representative_predecessor (cut : ℤ) (x : ZMod n) (hx : x ≠ (cut : ZMod n)) :
    representative cut (x - 1) = representative cut x - 1 := by
  obtain ⟨hLower, hUpper⟩ := representative_mem cut x
  have hNe : representative cut x ≠ cut - n := by
    intro he
    apply hx
    have h := congrArg (fun a : ℤ => (a : ZMod n)) he
    simpa [cast_representative] using h
  have hMem : representative cut x - 1 ∈ Set.Ico (cut - n) cut := ⟨by omega, by omega⟩
  have h : ((representative cut x - 1 : ℤ) : ZMod n) = x - 1 := by
    simp [Int.cast_sub]
  rw [← h]
  exact representative_intCast cut _ hMem

private theorem mem_cast_image {cut : ℤ} {S : Set ℤ} (hS : S ⊆ Set.Ico (cut - n) cut) (x : ZMod n) :
    x ∈ (fun a : ℤ => (a : ZMod n)) '' S ↔ representative cut x ∈ S := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    rwa [representative_intCast cut a (hS ha)]
  · intro hx
    exact ⟨_, hx, cast_representative cut x⟩

/-- An integer flow with all already used positions strictly inside the cut interval becomes
a cyclic flow. The wrap from `cut - 1` to `cut - n` inserts one extra used column at `cut`. -/
theorem reduce_integer_flow (cut : ℤ) (usedRows usedCols : Set ℤ) (right : ℤ → Bool)
    (hFlow : BinaryFlow 1 usedRows usedCols right)
    (hRows : usedRows ⊆ Set.Ioo (cut - n) cut) (hCols : usedCols ⊆ Set.Ioo (cut - n) cut)
    (hLeft : right (cut - n) = true) (hRight : right (cut - 1) = false) :
    BinaryFlow (1 : ZMod n) ((fun a : ℤ => (a : ZMod n)) '' usedRows)
      (insert (cut : ZMod n) ((fun a : ℤ => (a : ZMod n)) '' usedCols))
      (right ∘ representative cut) := by
  classical
  let rowSet := (fun a : ℤ => (a : ZMod n)) '' usedRows
  let colSet := (fun a : ℤ => (a : ZMod n)) '' usedCols
  have hRow (x : ZMod n) : x ∈ rowSet ↔ representative cut x ∈ usedRows :=
    mem_cast_image (fun _ h => ⟨(hRows h).1.le, (hRows h).2⟩) x
  have hCol (x : ZMod n) : x ∈ colSet ↔ representative cut x ∈ usedCols :=
    mem_cast_image (fun _ h => ⟨(hCols h).1.le, (hCols h).2⟩) x
  have hNotRow : (cut : ZMod n) ∉ rowSet := by
    intro h
    have hr := hRows ((hRow _).mp h)
    rw [representative_at_cut] at hr
    exact hr.1.false
  have hRowInd (x : ZMod n) : indicator rowSet x = indicator usedRows (representative cut x) := by
    simp [indicator, hRow]
  have hColInd (x : ZMod n) : indicator colSet x = indicator usedCols (representative cut x) := by
    simp [indicator, hCol]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    change rightWeight (right ∘ representative cut) x - rightWeight (right ∘ representative cut) (x - 1) =
      indicator (insert (cut : ZMod n) colSet) x - indicator rowSet x
    by_cases hx : x = (cut : ZMod n)
    · subst x
      simp [rightWeight, Function.comp_apply, representative_before_cut, representative_at_cut,
        indicator, hLeft, hRight, hNotRow]
    · have hInd : indicator (insert (cut : ZMod n) colSet) x = indicator colSet x := by
        simp [indicator, hx]
      rw [hInd, hRowInd, hColInd]
      simpa only [rightWeight, Function.comp_apply, representative_predecessor cut x hx] using
        hFlow.balance (representative cut x)
  · intro x hx
    exact hFlow.row _ ((hRow _).mp hx)
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with he | hc
    · rw [he]
      simpa only [Function.comp_apply, representative_before_cut] using hRight
    · have hNe : x ≠ (cut : ZMod n) := by
        intro he
        have hMem := hCols ((hCol _).mp hc)
        rw [he, representative_at_cut] at hMem
        exact hMem.1.false
      simpa only [Function.comp_apply, representative_predecessor cut x hNe] using
        hFlow.col _ ((hCol _).mp hc)

/-- The finite net change to the number of ones, relative to the negative half-line. -/
def integerCorrection (radius : ℤ) (right : ℤ → Bool) : ℤ :=
  ∑ x ∈ Finset.Icc (-radius) radius, (rightWeight right x - if x < 0 then 1 else 0)

/-- Moving the cut changes the number of one-rows by exactly the corresponding unit slope. -/
theorem cyclic_count_of_integer_tail (cut radius : ℤ) (right : ℤ → Bool)
    (hRadius : 0 ≤ radius) (hLo : cut - n ≤ -radius) (hHi : radius < cut)
    (hLeft : ∀ x < -radius, right x = true) (hRight : ∀ x > radius, right x = false) :
    (∑ x : ZMod n, rightWeight (right ∘ representative cut) x) =
      (n : ℤ) - cut + integerCorrection radius right := by
  classical
  let s := Finset.Ico (cut - n) cut
  let t := Finset.Icc (-radius) radius
  let e := representativeEquiv (n := n) cut
  let : Fintype (Set.Ico (cut - n) cut : Set ℤ) := Fintype.ofFinset s fun _ => Finset.mem_Ico
  have hReindex : (∑ x : ZMod n, rightWeight (right ∘ representative cut) x) = ∑ a ∈ s, rightWeight right a := by
    have h := Equiv.sum_comp e (fun a => rightWeight right a.val)
    change (∑ x : ZMod n, rightWeight (right ∘ representative cut) x) = _ at h
    exact h.trans (Finset.sum_subtype s (fun _ => Finset.mem_Ico) (rightWeight right)).symm
  let baseline (x : ℤ) : ℤ := if x < 0 then 1 else 0
  have hCountBaseline : (∑ a ∈ s, baseline a) = (n : ℤ) - cut := by
    have hFilt : s.filter (fun x => x < 0) = Finset.Ico (cut - n) 0 := by
      ext x
      simp only [s, Finset.mem_filter, Finset.mem_Ico]
      omega
    simp only [baseline]
    rw [← Finset.sum_filter, hFilt, Finset.sum_const, nsmul_eq_mul, mul_one,
      Int.card_Ico_of_le (cut - n) 0 (by omega)]
    omega
  have hSub : t ⊆ s := by
    intro x hx
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hx
    exact Finset.mem_Ico.mpr ⟨hLo.trans h₁, h₂.trans_lt hHi⟩
  have hDiff : (∑ a ∈ s, (rightWeight right a - baseline a)) = integerCorrection radius right := by
    apply (Finset.sum_subset hSub ?_).symm
    intro x _ hx
    have hAway : x < -radius ∨ radius < x := by
      have h : ¬(-radius ≤ x ∧ x ≤ radius) := fun hx' => hx (Finset.mem_Icc.mpr hx')
      omega
    rcases hAway with h | h
    · have hlt : x < 0 := by omega
      simp [rightWeight, hLeft x h, baseline, hlt]
    · have hGe : ¬x < 0 := by omega
      simp [rightWeight, hRight x h, baseline, hGe]
  rw [Finset.sum_sub_distrib, hCountBaseline] at hDiff
  rw [hReindex]
  omega

end HarmoniousTrees.TwoShift
