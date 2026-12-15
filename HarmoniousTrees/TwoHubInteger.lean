module

public import HarmoniousTrees.TwoShift

@[expose] public section

/-! Integer seeds and extensions for the bounded two-hub construction. -/

namespace HarmoniousTrees.TwoShift

/-- A row set with its least label omitted from the colours has a half-line flow. -/
theorem integer_flow_of_least_gap (usedRows : Set ℤ) (z : ℤ) (hz : z ∈ usedRows)
    (hLeast : ∀ w ∈ usedRows, z ≤ w) :
    BinaryFlow (1 : ℤ) usedRows (usedRows \ {z}) (fun x => decide (x < z)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x
    by_cases hRow : x ∈ usedRows
    · have hLe := hLeast _ hRow
      by_cases he : x = z
      · subst x
        simp [rightWeight, indicator, hz]
      · have hNear : z ≤ x - 1 := by omega
        simp [rightWeight, indicator, hRow, he, not_lt.mpr hLe, not_lt.mpr hNear]
    · by_cases he : x < z
      · have hEarlier : x - 1 < z := by omega
        simp [rightWeight, indicator, hRow, he, hEarlier]
      · have hNe : x ≠ z := fun h => hRow (h.symm ▸ hz)
        have hNear : z ≤ x - 1 := by omega
        simp [rightWeight, indicator, hRow, he, not_lt.mpr hNear]
  · intro x h
    exact decide_eq_false (not_lt.mpr (hLeast x h))
  · intro x h
    have hLe := hLeast x h.1
    have hNe : x ≠ z := h.2
    exact decide_eq_false (by omega)

/-- The short path with the two extra leaves attached at its second hub. -/
theorem short_integer_flow :
    BinaryFlow (1 : ℤ) ({0, 2, 1, -2, 3} : Set ℤ) ({2, 3, -1, 1} : Set ℤ)
      (fun x => decide (x < -2 ∨ x = -1)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x
    by_cases h₁ : x < -2 ∨ x = -1 <;> by_cases h₂ : x - 1 < -2 ∨ x - 1 = -1 <;>
      by_cases h₃ : x = 2 ∨ x = 3 ∨ x = -1 ∨ x = 1 <;>
      by_cases h₄ : x = 0 ∨ x = 2 ∨ x = 1 ∨ x = -2 ∨ x = 3 <;>
      simp only [rightWeight, indicator, Set.mem_insert_iff, Set.mem_singleton_iff,
        h₁, h₂, h₃, h₄, decide_true, decide_false, ite_true, ite_false, Bool.toNat_true, Bool.toNat_false] <;> omega
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    apply decide_eq_false
    omega
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    apply decide_eq_false
    omega

theorem integer_progression (start : ℤ) (length : ℕ) :
    progression start (1 : ℤ) length = Set.Ico start (start + length) := by
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [nsmul_one]
    exact ⟨by omega, by omega⟩
  · rintro ⟨ha, hb⟩
    refine ⟨(x - start).toNat, by omega, ?_⟩
    rw [nsmul_one, Int.toNat_of_nonneg (by omega : 0 ≤ x - start)]
    omega

theorem integer_progression_injective (start : ℤ) (length : ℕ) :
    Set.InjOn (fun i : ℕ => start + i • (1 : ℤ)) (Set.Iic length) := by
  intro i _ j _ h
  simp only [nsmul_one] at h
  omega

/-- Insert a positive shift at a fresh interval in the one-run. -/
theorem integer_clear_interval {usedRows usedCols : Set ℤ} {right : ℤ → Bool}
    (hFlow : BinaryFlow 1 usedRows usedCols right) (start d : ℤ) (hd : 0 < d)
    (hFresh : ∀ x ∈ Set.Icc start (start + d), x ∉ usedRows ∧ x ∉ usedCols)
    (hOne : ∀ x ∈ Set.Ico start (start + d), right x = true) :
    BinaryFlow 1 (insert start usedRows) (insert (start + d) usedCols)
      (changeRun (Set.Ico start (start + d)) false right) := by
  have hNat : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd.le
  have hClosed : Set.Ico start (start + (d.toNat + 1 : ℕ)) = Set.Icc start (start + d) := by
    ext x
    simp only [Set.mem_Ico, Set.mem_Icc, Nat.cast_add, Nat.cast_one, hNat]
    omega
  have h := clear_one_run hFlow (start := start) (length := d.toNat) (by omega)
    (integer_progression_injective start _) (by simpa only [integer_progression, hClosed] using hFresh)
    (by simpa only [integer_progression, hNat] using hOne)
  simpa only [nsmul_one, integer_progression, hNat] using h

/-- Insert a negative shift at a fresh interval in the zero-run. -/
theorem integer_fill_interval {usedRows usedCols : Set ℤ} {right : ℤ → Bool}
    (hFlow : BinaryFlow 1 usedRows usedCols right) (start d : ℤ) (hd : 0 < d)
    (hFresh : ∀ x ∈ Set.Icc start (start + d), x ∉ usedRows ∧ x ∉ usedCols)
    (hZero : ∀ x ∈ Set.Icc start (start + d), right x = false) :
    BinaryFlow 1 (insert (start + d) usedRows) (insert start usedCols)
      (changeRun (Set.Ico start (start + d)) true right) := by
  have hNat : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd.le
  have hClosed : Set.Ico start (start + (d.toNat + 1 : ℕ)) = Set.Icc start (start + d) := by
    ext x
    simp only [Set.mem_Ico, Set.mem_Icc, Nat.cast_add, Nat.cast_one, hNat]
    omega
  have h := fill_zero_run hFlow (start := start) (length := d.toNat) (by omega)
    (integer_progression_injective start _) (by simpa only [integer_progression, hClosed] using hFresh)
    (by simpa only [integer_progression, hClosed] using hZero)
  simpa only [nsmul_one, integer_progression, hNat] using h

/-- The integer allocation has one constant run on each side of its already used positions. -/
structure BoundedIntegerFlow (bound : ℤ) (usedRows usedCols : Set ℤ) (right : ℤ → Bool) : Prop where
  flow : BinaryFlow 1 usedRows usedCols right
  rows : usedRows ⊆ Set.Icc (-bound) bound
  cols : usedCols ⊆ Set.Icc (-bound) bound
  left : ∀ x < -bound, right x = true
  rightmost : ∀ x > bound, right x = false

theorem BoundedIntegerFlow.enlarge {bound cap : ℤ} {usedRows usedCols : Set ℤ} {right : ℤ → Bool}
    (h : BoundedIntegerFlow bound usedRows usedCols right) (hCap : bound ≤ cap) :
    BoundedIntegerFlow cap usedRows usedCols right := by
  refine ⟨h.flow, ?_, ?_, fun x hx => h.left x (by omega), fun x hx => h.rightmost x (by omega)⟩
  · intro x hx
    obtain ⟨h₁,h₂⟩ := h.rows hx
    exact ⟨by omega, by omega⟩
  · intro x hx
    obtain ⟨h₁,h₂⟩ := h.cols hx
    exact ⟨by omega, by omega⟩

private theorem extend_bounded_flow {bound cap x y : ℤ} {usedRows usedCols : Set ℤ} {right next : ℤ → Bool}
    (h : BoundedIntegerFlow bound usedRows usedCols right) (hCap : bound ≤ cap)
    (hX : x ∈ Set.Icc (-cap) cap) (hY : y ∈ Set.Icc (-cap) cap)
    (hFlow : BinaryFlow 1 (insert x usedRows) (insert y usedCols) next)
    (hAgree : ∀ a, a ∉ Set.Icc (-cap) cap → next a = right a) :
    BoundedIntegerFlow cap (insert x usedRows) (insert y usedCols) next := by
  have h' := h.enlarge hCap
  refine ⟨hFlow, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact hX
    · exact h'.rows hw
  · intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact hY
    · exact h'.cols hw
  · intro w hw
    rw [hAgree w (fun hm => (not_lt_of_ge hm.1) hw)]
    exact h'.left w hw
  · intro w hw
    rw [hAgree w (fun hm => (not_lt_of_ge hm.2) hw)]
    exact h'.rightmost w hw

/-- Each new vertex can be given a fresh row with the prescribed parent shift. The two runs
outside the occupied interval remain available, with a linear increase in radius. -/
theorem BoundedIntegerFlow.insert_shift {bound P s : ℤ} {usedRows usedCols : Set ℤ} {right : ℤ → Bool}
    (h : BoundedIntegerFlow bound usedRows usedCols right) (hBound : 0 ≤ bound) (hShift : |s| ≤ P) :
    ∃ x : ℤ, ∃ next : ℤ → Bool, x ∉ usedRows ∧ x + s ∉ usedCols ∧
      BoundedIntegerFlow (bound + P + 2) (insert x usedRows) (insert (x + s) usedCols) next := by
  classical
  obtain ⟨hNegP, hPosP⟩ := abs_le.mp hShift
  have hP : 0 ≤ P := (abs_nonneg s).trans hShift
  let cap := bound + P + 2
  have hCap : bound ≤ cap := by dsimp [cap]; omega
  have hFresh (w : ℤ) (hw : w < -bound ∨ bound < w) : w ∉ usedRows ∧ w ∉ usedCols := by
    refine ⟨fun hr => ?_, fun hc => ?_⟩
    · obtain ⟨h₁,h₂⟩ := h.rows hr
      omega
    · obtain ⟨h₁,h₂⟩ := h.cols hc
      omega
  rcases lt_trichotomy 0 s with hPos | rfl | hNeg
  · let x := -bound - 1 - s
    have hFreshInterval (w : ℤ) (hw : w ∈ Set.Icc x (x + s)) : w ∉ usedRows ∧ w ∉ usedCols := by
      have hw' := hw.2
      exact hFresh w (Or.inl (by dsimp [x] at hw'; omega))
    have hx : x ∈ Set.Icc (-cap) cap := by dsimp [x, cap]; exact ⟨by omega, by omega⟩
    have hy : x + s ∈ Set.Icc (-cap) cap := by dsimp [x, cap]; exact ⟨by omega, by omega⟩
    let next := changeRun (Set.Ico x (x + s)) false right
    have hFlow := integer_clear_interval h.flow x s hPos hFreshInterval (by
      intro w hw
      have hw' := hw.2
      exact h.left w (by dsimp [x] at hw'; omega))
    refine ⟨x, next, (hFreshInterval _ ⟨le_rfl, by omega⟩).1,
      (hFreshInterval _ ⟨by omega, le_rfl⟩).2, extend_bounded_flow h hCap hx hy hFlow ?_⟩
    intro w hw
    have hOutside : w ∉ Set.Ico x (x + s) := fun he => hw
      ⟨hx.1.trans he.1, he.2.le.trans hy.2⟩
    simp [next, changeRun, hOutside]
  · let x := bound + 2
    have hOutside : bound < x := by dsimp [x]; omega
    have hx : x ∈ Set.Icc (-cap) cap := by dsimp [x, cap]; exact ⟨by omega, by omega⟩
    have hFlow := insert_coincident h.flow (hFresh x (Or.inr hOutside)).1 (hFresh x (Or.inr hOutside)).2
      (h.rightmost _ hOutside) (h.rightmost _ (by dsimp [x]; omega))
    refine ⟨x, right, (hFresh _ (Or.inr hOutside)).1, ?_, ?_⟩
    · simpa only [add_zero] using (hFresh x (Or.inr hOutside)).2
    · simpa only [add_zero] using extend_bounded_flow h hCap hx hx hFlow (fun _ _ => rfl)
  · let start := bound + 2
    let x := start - s
    have hEq : x + s = start := sub_add_cancel _ _
    have hFreshInterval (w : ℤ) (hw : w ∈ Set.Icc start (start + (-s))) : w ∉ usedRows ∧ w ∉ usedCols := by
      have hw' := hw.1
      exact hFresh w (Or.inr (by dsimp [start] at hw'; omega))
    have hx : x ∈ Set.Icc (-cap) cap := by dsimp [x, start, cap]; exact ⟨by omega, by omega⟩
    have hy : start ∈ Set.Icc (-cap) cap := by dsimp [start, cap]; exact ⟨by omega, by omega⟩
    have hStartEnd : start + (-s) = x := by simp [x, sub_eq_add_neg]
    let next := changeRun (Set.Ico start (start + (-s))) true right
    have hFlow := integer_fill_interval h.flow start (-s) (by omega) hFreshInterval (by
      intro w hw
      have hw' := hw.1
      exact h.rightmost w (by dsimp [start] at hw'; omega))
    rw [hStartEnd] at hFlow
    refine ⟨x, next, ?_, ?_, ?_⟩
    · exact (hFresh _ (Or.inr (by dsimp [x, start]; omega))).1
    · rw [hEq]
      exact (hFresh _ (Or.inr (by dsimp [start]; omega))).2
    · rw [hEq]
      refine extend_bounded_flow h hCap hx hy (by simpa only [next, hStartEnd] using hFlow) ?_
      intro w hw
      have hOutside : w ∉ Set.Ico start (start + (-s)) := by
        intro he
        have hWe := he.2
        rw [hStartEnd] at hWe
        exact hw ⟨hy.1.trans he.1, hWe.le.trans hx.2⟩
      simp [next, changeRun, hOutside]

/-- Replace a first edge of colour `a` by three edges, retaining colour `a` and adding the
two rows and two colours needed for `0, 4M, a - 4M, a`. -/
theorem BoundedIntegerFlow.lengthen_first_edge {M a : ℤ} {usedRows usedCols : Set ℤ} {right : ℤ → Bool}
    (h : BoundedIntegerFlow M usedRows usedCols right) (hA : 0 < a) (ha : a ≤ M) :
    let u := 4 * M
    let start := a - u
    let next := changeRun (Set.Ico start (start + a)) false right
    u ∉ usedRows ∧ u ∉ usedCols ∧ start ∉ usedRows ∧ start + a ∉ usedCols ∧
      BoundedIntegerFlow (4 * M) (insert start (insert u usedRows)) (insert (start + a) (insert u usedCols)) next := by
  classical
  let u := 4 * M
  let start := a - u
  have hM : 1 ≤ M := by omega
  have hCap : M ≤ u := by dsimp [u]; omega
  have hU : M < u := by dsimp [u]; omega
  have hUPrev : M < u - 1 := by dsimp [u]; omega
  have hUR : u ∉ usedRows := fun hu => (not_le_of_gt hU) (h.rows hu).2
  have hUC : u ∉ usedCols := fun hu => (not_le_of_gt hU) (h.cols hu).2
  have hBelow (x : ℤ) (hx : x ≤ start + a) : x < -M := by dsimp [start, u] at hx; omega
  have hStartR : start ∉ usedRows := fun hs =>
    (not_lt_of_ge (h.rows hs).1) (hBelow _ (by omega))
  have hFinishC : start + a ∉ usedCols := fun hs =>
    (not_lt_of_ge (h.cols hs).1) (hBelow _ le_rfl)
  have hFirst := insert_coincident h.flow hUR hUC (h.rightmost _ hU) (h.rightmost _ hUPrev)
  have hFresh (x : ℤ) (hx : x ∈ Set.Icc start (start + a)) :
      x ∉ insert u usedRows ∧ x ∉ insert u usedCols := by
    have hb := hBelow x hx.2
    have hNe : x ≠ u := by omega
    simp only [Set.mem_insert_iff, not_or]
    exact ⟨⟨hNe, fun hr => (not_lt_of_ge (h.rows hr).1) hb⟩,
      ⟨hNe, fun hc => (not_lt_of_ge (h.cols hc).1) hb⟩⟩
  have hSecond := integer_clear_interval hFirst start a hA hFresh
    (fun x hx => h.left x (hBelow _ hx.2.le))
  have hUbound : u ∈ Set.Icc (-u) u := ⟨by dsimp [u]; omega, le_rfl⟩
  have firstFlow : BoundedIntegerFlow u (insert u usedRows) (insert u usedCols) right :=
    extend_bounded_flow h hCap hUbound hUbound hFirst (fun _ _ => rfl)
  have hStart : start ∈ Set.Icc (-u) u := by dsimp [start, u]; exact ⟨by omega, by omega⟩
  have hFinish : start + a ∈ Set.Icc (-u) u := by dsimp [start, u]; exact ⟨by omega, by omega⟩
  refine ⟨hUR, hUC, hStartR, hFinishC, extend_bounded_flow firstFlow le_rfl hStart hFinish hSecond ?_⟩
  intro x hx
  have hOutside : x ∉ Set.Ico start (start + a) := fun he => hx
    ⟨hStart.1.trans he.1, he.2.le.trans hFinish.2⟩
  change changeRun (Set.Ico start (start + a)) false right x = right x
  rw [changeRun, if_neg hOutside]

end HarmoniousTrees.TwoShift
