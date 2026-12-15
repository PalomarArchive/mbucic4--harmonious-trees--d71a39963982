module

public import HarmoniousTrees.Compact.PaletteSurvival
public import HarmoniousTrees.Compact.PaletteStepLaw
public import HarmoniousTrees.Compact.PaletteWalks
public import HarmoniousTrees.TradePlacement

@[expose] public section

/-! Testing all visited sites of a repeated digit block after the two initial moves. -/

namespace HarmoniousTrees.Compact

open Finset CycleTrades DenseExact TradePlacement

variable {n : ℕ} [NeZero n] {I : Type*} [Fintype I]

noncomputable def deletedSiteIndicator (live : Finset (ZMod n)) (x : ZMod n) : ℝ :=
  if x ∈ live then 0 else 1

theorem expected_dead_translated_word_le {s k r : ℕ} (hs : 0 < s) (hk : k * s ≤ n) (hkr : k ≤ r + 1)
    (shift : I → ZMod n) (law : FiniteLaw I) (forward : Bool) (base : ZMod n)
    (rows columns : Finset (ZMod n)) (word : List (Edge I (ZMod n))) (H : ℝ)
    (hRows : ∀ z, ∑ x ∈ shiftSegment r z (s : ZMod n),
      doubleAverage shift law.weight forward (deletedSiteIndicator rows) x ≤ H)
    (hColumns : ∀ z, ∑ x ∈ shiftSegment r z (s : ZMod n),
      doubleAverage shift law.weight forward (deletedSiteIndicator columns) x ≤ H) :
    let step : ZMod n := if forward then s else -(s : ZMod n)
    (law.pair law).expect (fun p => ∑ t ∈ range k, deadTargetCount rows columns
      (word.map (edgeTranslation (base + initialStepShift shift forward p + t • step)))) ≤ (word.length : ℝ) * H := by
  classical
  intro step
  let x (p : I × I) (t : ℕ) := base + initialStepShift shift forward p + t • step
  let bad (e : Edge I (ZMod n)) (t : ZMod n) : ℝ :=
    if liveSite rows columns (vertexTranslation t e.target) then 0 else 1
  have hScore (e : Edge I (ZMod n)) :
      (law.pair law).expect (fun p => ∑ t ∈ range k, bad e (x p t)) ≤ H := by
    cases hSite : e.target with
    | inl off =>
      have he (p : I × I) (t : ℕ) : bad e (x p t) = deletedSiteIndicator rows
          (base + initialStepShift shift forward p + off + t • step) := by
        have hAdd : off + x p t = base + initialStepShift shift forward p + off + t • step := by dsimp [x]; abel
        have hv : vertexTranslation (x p t) (.inl off : Sum (ZMod n) (ZMod n)) = .inl (off + x p t) := rfl
        change (if liveSite rows columns (vertexTranslation (x p t) e.target) then 0 else 1) = _
        rw [hSite, hv, ← hAdd]
        by_cases hx : off + x p t ∈ rows <;> simp only [liveSite, deletedSiteIndicator, hx, ite_true, ite_false]
      simp only [he]
      exact expected_initial_steps_digit_probe hs hk hkr shift law forward base off (deletedSiteIndicator rows)
        (fun y => by unfold deletedSiteIndicator; split_ifs <;> norm_num) H hRows
    | inr off =>
      have he (p : I × I) (t : ℕ) : bad e (x p t) = deletedSiteIndicator columns
          (base + initialStepShift shift forward p + off + t • step) := by
        have hAdd : off + x p t = base + initialStepShift shift forward p + off + t • step := by dsimp [x]; abel
        have hv : vertexTranslation (x p t) (.inr off : Sum (ZMod n) (ZMod n)) = .inr (off + x p t) := rfl
        change (if liveSite rows columns (vertexTranslation (x p t) e.target) then 0 else 1) = _
        rw [hSite, hv, ← hAdd]
        by_cases hx : off + x p t ∈ columns <;> simp only [liveSite, deletedSiteIndicator, hx, ite_true, ite_false]
      simp only [he]
      exact expected_initial_steps_digit_probe hs hk hkr shift law forward base off (deletedSiteIndicator columns)
        (fun y => by unfold deletedSiteIndicator; split_ifs <;> norm_num) H hColumns
  change (law.pair law).expect (fun p => ∑ t ∈ range k, deadTargetCount rows columns
    (word.map (edgeTranslation (x p t)))) ≤ _
  induction word with
  | nil => simp [deadTargetCount]
  | cons e rest ih =>
    have hCons (p : I × I) (t : ℕ) : deadTargetCount rows columns ((e :: rest).map (edgeTranslation (x p t))) =
      bad e (x p t) + deadTargetCount rows columns (rest.map (edgeTranslation (x p t))) := by
      simp only [deadTargetCount, List.map_cons, List.sum_cons, bad, target_edgeTranslation]
    simp_rw [hCons, sum_add_distrib, FiniteLaw.expect_add, List.length_cons, Nat.cast_add, Nat.cast_one]
    exact (add_le_add (hScore e) ih).trans_eq (by ring)

omit [NeZero n] [Fintype I] in
private theorem deadTargetCount_flatMap_range (rows columns : Finset (ZMod n))
    (path : ℕ → List (Edge I (ZMod n))) (k : ℕ) :
    deadTargetCount rows columns ((List.range k).flatMap path) = ∑ t ∈ range k, deadTargetCount rows columns (path t) := by
  induction k with
  | zero => simp [deadTargetCount]
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, sum_range_succ]
    have hAppend : deadTargetCount rows columns ((List.range k).flatMap path ++ path k) =
        deadTargetCount rows columns ((List.range k).flatMap path) + deadTargetCount rows columns (path k) := by
      simp only [deadTargetCount, List.map_append, List.sum_append]
    rw [hAppend, ih]

theorem expected_dead_digit_block_le {s k r : ℕ} (hs : 0 < s) (hk : k * s ≤ n) (hkr : k ≤ r + 1)
    (shift : I → ZMod n) (law : FiniteLaw I) (forward : Bool) (base : ZMod n)
    (rows columns : Finset (ZMod n)) (word : List (I × I)) (H : ℝ)
    (hWord : TradeWalk.shiftSum shift word = (s : ZMod n))
    (hRows : ∀ z, ∑ x ∈ shiftSegment r z (s : ZMod n),
      doubleAverage shift law.weight forward (deletedSiteIndicator rows) x ≤ H)
    (hColumns : ∀ z, ∑ x ∈ shiftSegment r z (s : ZMod n),
      doubleAverage shift law.weight forward (deletedSiteIndicator columns) x ≤ H) :
    (law.pair law).expect (fun p => deadTargetCount rows columns
      (realisedWord shift (repeatWord word k) (sideVertex forward (base + initialStepShift shift forward p)))) ≤
        (2 * (word.length : ℝ)) * H := by
  have hRealise (p : I × I) := realisedWord_repeat_as_translates shift word k forward
    (base + initialStepShift shift forward p) (s : ZMod n) hWord
  simp_rw [hRealise, deadTargetCount_flatMap_range]
  have hBound := expected_dead_translated_word_le hs hk hkr shift law forward base rows columns
    (realisedWord shift word (sideVertex forward 0)) H hRows hColumns
  simpa only [realisedWord_length, Nat.cast_mul, Nat.cast_ofNat] using hBound

end HarmoniousTrees.Compact
