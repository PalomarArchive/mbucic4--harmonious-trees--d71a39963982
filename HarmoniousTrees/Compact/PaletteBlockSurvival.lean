module

public import HarmoniousTrees.Compact.PaletteRepeatSurvival

@[expose] public section

/-! Adding the visit bounds for all successive digit blocks of a palette walk. -/

namespace HarmoniousTrees.Compact

open Finset CycleTrades DenseExact TradeWalk

variable {n : ℕ} [NeZero n] {I : Type*}

structure PaletteDigitBlock (shift : I → ZMod n) (r : ℕ) where
  word : List (I × I)
  step : ℕ
  copies : ℕ
  positive : 0 < step
  bounded : copies ≤ r + 1
  noWrap : copies * step ≤ n
  displacement : shiftSum shift word = (step : ZMod n)

def PaletteDigitBlock.concatenate {shift : I → ZMod n} {r : ℕ}
    (blocks : List (PaletteDigitBlock shift r)) : List (I × I) :=
  blocks.flatMap (fun block => repeatWord block.word block.copies)

theorem expected_dead_digit_blocks_le [Fintype I] {shift : I → ZMod n} {r : ℕ}
    (law : FiniteLaw I) (forward : Bool) (base : ZMod n) (rows columns : Finset (ZMod n))
    (blocks : List (PaletteDigitBlock shift r)) (H : ℝ)
    (hRows : ∀ block ∈ blocks, ∀ z, ∑ x ∈ shiftSegment r z (block.step : ZMod n),
      doubleAverage shift law.weight forward (deletedSiteIndicator rows) x ≤ H)
    (hColumns : ∀ block ∈ blocks, ∀ z, ∑ x ∈ shiftSegment r z (block.step : ZMod n),
      doubleAverage shift law.weight forward (deletedSiteIndicator columns) x ≤ H) :
    (law.pair law).expect (fun p => deadTargetCount rows columns
      (realisedWord shift (PaletteDigitBlock.concatenate blocks) (sideVertex forward (base + initialStepShift shift forward p)))) ≤
        ((blocks.map (fun b => 2 * (b.word.length : ℝ))).sum) * H := by
  induction blocks generalizing base with
  | nil =>
    have he (p : I × I) : realisedWord shift (PaletteDigitBlock.concatenate (shift := shift) (r := r) [])
        (sideVertex forward (base + initialStepShift shift forward p)) = [] := by
      cases forward <;> rfl
    simp [he, deadTargetCount]
  | cons block rest ih =>
    let d := (block.copies : ℕ) • (block.step : ZMod n)
    let start' := if forward then base + d else base - d
    have hTail (p : I × I) : realisedFinish d (sideVertex forward (base + initialStepShift shift forward p)) =
        sideVertex forward (start' + initialStepShift shift forward p) := by
      cases forward
      · change (.inr ((base + initialStepShift shift false p) - d) : Sum (ZMod n) (ZMod n)) =
            .inr ((base - d) + initialStepShift shift false p)
        congr 1
        abel
      · change (.inl ((base + initialStepShift shift true p) + d) : Sum (ZMod n) (ZMod n)) =
            .inl ((base + d) + initialStepShift shift true p)
        congr 1
        abel
    have hHead := expected_dead_digit_block_le block.positive block.noWrap block.bounded shift law forward base
      rows columns block.word H block.displacement (hRows _ (List.mem_cons_self ..)) (hColumns _ (List.mem_cons_self ..))
    have hRest := ih start' (fun b hb => hRows b (List.mem_cons_of_mem _ hb))
      (fun b hb => hColumns b (List.mem_cons_of_mem _ hb))
    have hDisp : shiftSum shift (repeatWord block.word block.copies) = d := by
      rw [shiftSum_repeatWord, block.displacement]
    simp only [PaletteDigitBlock.concatenate, List.flatMap_cons, realisedWord_append, hDisp, hTail,
      deadTargetCount_append, FiniteLaw.expect_add, List.map_cons, List.sum_cons]
    exact (add_le_add hHead hRest).trans_eq (by ring)

def paletteDigitBlock (shift : I → ZMod n) {r D : ℕ} (hr : 0 < r)
    (z : ZMod n) (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n)))
    (j : Fin D) : PaletteDigitBlock shift r where
  word := (group j).word
  step := r ^ j.val
  copies := DigitTrades.digit r z.val j.val
  positive := pow_pos hr _
  bounded := (Nat.mod_lt _ hr).le.trans (Nat.le_succ _)
  noWrap := (digit_displacement_le r z.val j.val).trans z.val_lt.le
  displacement := by simpa only [nsmul_eq_mul, mul_one] using (group j).shift_of_word

theorem paletteDigitBlock_concatenate (shift : I → ZMod n) {r D : ℕ} (hr : 0 < r)
    (z : ZMod n) (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n))) :
    PaletteDigitBlock.concatenate ((List.finRange D).map (paletteDigitBlock shift hr z group)) =
      digitWord shift 1 r D z.val group := by
  simp only [PaletteDigitBlock.concatenate, List.flatMap_map]
  rfl

theorem expected_dead_palette_digits_le [Fintype I] (shift : I → ZMod n) {r D : ℕ} (hr : 0 < r)
    (law : FiniteLaw I) (forward : Bool) (base : ZMod n) (rows columns : Finset (ZMod n))
    (z : ZMod n) (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n))) (H : ℝ)
    (hRows : ∀ j : Fin D, ∀ x, ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n),
      doubleAverage shift law.weight forward (deletedSiteIndicator rows) y ≤ H)
    (hColumns : ∀ j : Fin D, ∀ x, ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n),
      doubleAverage shift law.weight forward (deletedSiteIndicator columns) y ≤ H) :
    (law.pair law).expect (fun p => deadTargetCount rows columns
      (realisedWord shift (digitWord shift 1 r D z.val group) (sideVertex forward (base + initialStepShift shift forward p)))) ≤
        (4 * (D : ℝ)) * H := by
  let block := paletteDigitBlock shift hr z group
  let blocks := (List.finRange D).map block
  have hConcat : PaletteDigitBlock.concatenate blocks = digitWord shift 1 r D z.val group :=
    paletteDigitBlock_concatenate shift hr z group
  have hBudget : ((blocks.map (fun b => 2 * (b.word.length : ℝ))).sum) = 4 * (D : ℝ) := by
    norm_num [blocks, block, paletteDigitBlock, DigitPathGroup.word, List.map_map, Function.comp_def,
      List.map_const', mul_comm]
  have hb := expected_dead_digit_blocks_le law forward base rows columns blocks H
    (fun b hb => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb; exact hRows j)
    (fun b hb => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb; exact hColumns j)
  simpa only [hConcat, hBudget] using hb

omit [NeZero n] in
theorem realisedFinish_initialPair (shift : I → ZMod n) (forward : Bool) (x : ZMod n) (p : I × I) :
    realisedFinish (shiftSum shift [p]) (sideVertex forward x) =
      sideVertex forward (x + initialStepShift shift forward p) := by
  cases forward <;> simp [realisedFinish, sideVertex, initialStepShift, shiftSum, sub_eq_add_neg, add_comm]

omit [NeZero n] in
theorem expected_dead_initial_pair_le [Fintype I] (shift : I → ZMod n) (law : FiniteLaw I)
    (forward : Bool) (base : ZMod n) (rows columns : Finset (ZMod n)) (H : ℝ)
    (hFirst : shiftAverage (fun i => if forward then shift i else -shift i) law.weight
      (deletedSiteIndicator (if forward then columns else rows)) base ≤ H)
    (hSecond : doubleAverage shift law.weight forward (deletedSiteIndicator (if forward then rows else columns)) base ≤ H) :
    (law.pair law).expect (fun p => deadTargetCount rows columns (realisedWord shift [p] (sideVertex forward base))) ≤
      2 * H := by
  let first (p : I × I) := deletedSiteIndicator (if forward then columns else rows)
    (base + (if forward then shift p.1 else -shift p.1))
  let second (p : I × I) := deletedSiteIndicator (if forward then rows else columns)
    (base + initialStepShift shift forward p)
  have hScore (p : I × I) : deadTargetCount rows columns (realisedWord shift [p] (sideVertex forward base)) =
      first p + second p := by
    cases forward
    · have he : realisedWord shift [p] (.inr base) =
          [.negative p.1 (base + -shift p.1) base,
            .positive p.2 (base + -shift p.1) (base + -shift p.1 - -shift p.2)] := rfl
      simp only [sideVertex, Bool.false_eq_true, ite_false, he, deadTargetCount, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, Edge.target, liveSite, first, second, deletedSiteIndicator,
        initialStepShift, sub_neg_eq_add, add_assoc]
      by_cases h₁ : base + -shift p.1 ∈ rows <;>
        by_cases h₂ : base + (-shift p.1 + shift p.2) ∈ columns <;> simp only [h₁, h₂, ite_true, ite_false]
    · simp only [sideVertex, ite_true, realisedWord, steps, CycleTrades.arcs, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, deadTargetCount, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, Edge.target, liveSite, first, second, deletedSiteIndicator, initialStepShift,
        sub_eq_add_neg, add_assoc]
      by_cases h₁ : base + shift p.1 ∈ columns <;>
        by_cases h₂ : base + (shift p.1 + -shift p.2) ∈ rows <;> simp only [h₁, h₂, ite_true, ite_false]
  simp_rw [hScore, FiniteLaw.expect_add]
  have hAvg₁ : (law.pair law).expect first ≤ H := by
    rw [FiniteLaw.expect_pair]
    simp only [first, FiniteLaw.expect_const]
    exact hFirst
  have hAvg₂ : (law.pair law).expect second ≤ H :=
    (expect_initialStepShift shift law forward (deletedSiteIndicator (if forward then rows else columns)) base).le.trans hSecond
  linarith

theorem expected_dead_palette_word_le [Fintype I] (shift : I → ZMod n) {r D : ℕ} (hr : 0 < r)
    (law : FiniteLaw I) (forward : Bool) (base : ZMod n) (rows columns : Finset (ZMod n))
    (z : ZMod n) (group : ∀ j : Fin D, DigitPathGroup shift (r ^ j.val : ℕ)) (H : ℝ)
    (hFirst : shiftAverage (fun i => if forward then shift i else -shift i) law.weight
      (deletedSiteIndicator (if forward then columns else rows)) base ≤ H)
    (hSecond : doubleAverage shift law.weight forward
      (deletedSiteIndicator (if forward then rows else columns)) base ≤ H)
    (hRows : ∀ j : Fin D, ∀ x, ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n),
      doubleAverage shift law.weight forward (deletedSiteIndicator rows) y ≤ H)
    (hColumns : ∀ j : Fin D, ∀ x, ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n),
      doubleAverage shift law.weight forward (deletedSiteIndicator columns) y ≤ H) :
    (law.pair law).expect (fun p => deadTargetCount rows columns
      (realisedWord shift (paletteWord shift r D p z group) (sideVertex forward base))) ≤
        (2 + 4 * (D : ℝ)) * H := by
  let word := digitWord shift 1 r D z.val (fun j => by simpa [nsmul_eq_mul] using group j)
  have hWord (p : I × I) : paletteWord shift r D p z group = [p] ++ word := rfl
  simp_rw [hWord, realisedWord_append, realisedFinish_initialPair, deadTargetCount_append, FiniteLaw.expect_add]
  rw [add_mul]
  exact add_le_add (expected_dead_initial_pair_le shift law forward base rows columns H hFirst hSecond)
    (expected_dead_palette_digits_le shift hr law forward base rows columns z _ H hRows hColumns)

/-- The digit choices may use any law independent of the first two moves. -/
theorem probability_dead_palette_word_le {A : Type*} [Fintype A] [Fintype I] (shift : I → ZMod n)
    {r D : ℕ} (hr : 0 < r) (law : FiniteLaw I) (digits : FiniteLaw A)
    (residue : A → ZMod n) (groups : A → ∀ j : Fin D, DigitPathGroup shift (r ^ j.val : ℕ))
    (forward : Bool) (base : ZMod n) (rows columns : Finset (ZMod n)) (H : ℝ)
    (hStart : liveSite rows columns (sideVertex forward base))
    (hFirst : shiftAverage (fun i => if forward then shift i else -shift i) law.weight
      (deletedSiteIndicator (if forward then columns else rows)) base ≤ H)
    (hSecond : doubleAverage shift law.weight forward
      (deletedSiteIndicator (if forward then rows else columns)) base ≤ H)
    (hRows : ∀ j : Fin D, ∀ x, ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n),
      doubleAverage shift law.weight forward (deletedSiteIndicator rows) y ≤ H)
    (hColumns : ∀ j : Fin D, ∀ x, ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n),
      doubleAverage shift law.weight forward (deletedSiteIndicator columns) y ≤ H) :
    (digits.pair (law.pair law)).probability (fun p => ¬ ∀ e ∈
      realisedWord shift (paletteWord shift r D p.2 (residue p.1) (groups p.1)) (sideVertex forward base),
        isLiveEdge rows columns e) ≤ (2 + 4 * (D : ℝ)) * H := by
  let word (p : A × (I × I)) := paletteWord shift r D p.2 (residue p.1) (groups p.1)
  let start := sideVertex forward base
  refine (probability_dead_walk_le_expect (digits.pair (law.pair law)) rows columns
    (fun p => realisedWord shift (word p) start) start
    (fun p => realisedFinish (shiftSum shift (word p)) start) hStart
      (fun p => realisedWord_traces shift (word p) start)).trans ?_
  rw [FiniteLaw.expect_pair, ← digits.expect_const ((2 + 4 * (D : ℝ)) * H)]
  exact digits.expect_le (fun a => expected_dead_palette_word_le shift hr law forward base
    rows columns (residue a) (groups a) H hFirst hSecond hRows hColumns)

end HarmoniousTrees.Compact
