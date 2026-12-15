module

public import HarmoniousTrees.Compact.PaletteDigitRuns
public import HarmoniousTrees.Compact.PaletteRelationWords

@[expose] public section

/-! A uniform bound on the number of short straight runs in a catalogue word. -/

namespace HarmoniousTrees.Compact

open TradeWalk CubeTransfers

variable {I : Type*} [DecidableEq I] {n r D dim : ℕ} [NeZero n]

private def PaletteRunsValid (shift : I → ZMod n) (r : ℕ) (good : ZMod n → Prop)
    (runs : List ((I × I) × ℕ)) : Prop :=
  ∀ run ∈ runs, run.2 ≤ r ∧ (1 < run.2 → good (shift run.1.1 - shift run.1.2))

private theorem PaletteRunsValid.append {shift : I → ZMod n} {good : ZMod n → Prop}
    {a b : List ((I × I) × ℕ)} (ha : PaletteRunsValid shift r good a)
    (hb : PaletteRunsValid shift r good b) : PaletteRunsValid shift r good (a ++ b) := by
  intro run h
  rcases List.mem_append.mp h with h | h
  · exact ha run h
  · exact hb run h

private def groupRuns {shift : I → ZMod n} {d : ZMod n}
    (group : DigitPathGroup shift d) (k : ℕ) : List ((I × I) × ℕ) :=
  [((group.y, group.x), k), ((group.w, group.z), k)]

private theorem groupRuns_valid {shift : I → ZMod n} {d : ZMod n}
    (group : DigitPathGroup shift d) {k : ℕ} (hk : k ≤ r)
    (good : ZMod n → Prop)
    (hg : good (shift group.y - shift group.x) ∧ good (shift group.w - shift group.z)) :
    PaletteRunsValid shift r good (groupRuns group k) := by
  intro u hu
  simp only [groupRuns, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · exact ⟨hk, fun _ => hg.1⟩
  · exact ⟨hk, fun _ => hg.2⟩

private theorem groupRuns_word {shift : I → ZMod n} {d : ZMod n}
    (group : DigitPathGroup shift d) (k : ℕ) :
    paletteRunWord (groupRuns group k) = group.batchedWord k := by
  simp [paletteRunWord, groupRuns, DigitPathGroup.batchedWord]

private theorem groupRuns_one {shift : I → ZMod n} {d : ZMod n}
    (group : DigitPathGroup shift d) :
    paletteRunWord (groupRuns group 1) = group.word := by
  simp [paletteRunWord, groupRuns, repeatWord, DigitPathGroup.word]

theorem signedPaletteRelationWord_runs (shift : I → ZMod n) (hr : 0 < r)
    (input representative : Cube dim → I)
    (group : ∀ x : Cube dim, ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n)))
    (good : ZMod n → Prop) (hNeg : ∀ d, good d → good (-d))
    (hGroups : ∀ x j, good (shift (group x j).y - shift (group x j).x) ∧
      good (shift (group x j).w - shift (group x j).z))
    (row : PaletteRelationRow dim D) (sign : Bool) :
    ∃ runs : List ((I × I) × ℕ), runs.length ≤ 4 * D + 4 ∧
      paletteRunWord runs = signedPaletteRelationWord shift input representative group row sign ∧
      ∀ run ∈ runs, run.2 ≤ r ∧ (1 < run.2 → good (shift run.1.1 - shift run.1.2)) := by
  have hDigits (x : Cube dim) (z : ℕ) :
      PaletteRunsValid shift r good (paletteDigitRuns shift 1 r D z (group x)) :=
    fun run h => let b := paletteDigitRuns_good shift 1 hr (group x) good (hGroups x) run h
      ⟨b.1, fun _ => b.2⟩
  have hUnit (x y : Cube dim) (a b : I) :
      ∃ runs, runs.length ≤ 4 * D + 4 ∧
        paletteRunWord runs = paletteUnitTrade shift r D (group x) (group y) a b ∧
        PaletteRunsValid shift r good runs := by
    let first := paletteDigitRuns shift 1 r D (shift a).val (group x)
    let last := paletteDigitRuns shift 1 r D (shift b).val (group y)
    let single : List ((I × I) × ℕ) := [((a, b), 1)]
    have hSingle : PaletteRunsValid shift r good single := by
      intro run h
      have e : run = ((a, b), 1) := List.mem_singleton.mp h
      subst run
      exact ⟨hr, fun h => (Nat.lt_irrefl 1 h).elim⟩
    refine ⟨single ++ (negateRuns first ++ last), ?_, ?_,
      hSingle.append (PaletteRunsValid.append (negateRuns_good shift first r good hNeg
        (hDigits x (shift a).val)) (hDigits y (shift b).val))⟩
    · simp only [List.length_append, single, List.length_cons, List.length_nil, negateRuns, List.length_map,
        first, last, paletteDigitRuns_length]
      omega
    · rw [paletteRunWord_append, paletteRunWord_append, paletteRunWord_negate]
      simp only [first, last, paletteDigitRuns_word_eq, paletteUnitTrade, residueTradeWord]
      simp [single, paletteRunWord, repeatWord]
  have hRow (row : PaletteRelationRow dim D) :
      ∃ runs, runs.length ≤ 4 * D + 4 ∧
        paletteRunWord runs = paletteRelationWord shift input representative group row ∧
        PaletteRunsValid shift r good runs := by
    rcases row with x | x | ⟨j, x⟩ | ⟨_, e⟩ | ⟨j, e⟩
    · exact hUnit x x _ _
    · refine ⟨paletteDigitRuns shift 1 r D n (group x), ?_, paletteDigitRuns_word_eq .., hDigits x n⟩
      rw [paletteDigitRuns_length]
      omega
    · by_cases hj : j.val + 1 < D
      · let first := groupRuns (group x j) r
        let last := groupRuns (group x ⟨j.val + 1, hj⟩) 1
        refine ⟨first ++ negateRuns last, ?_, ?_, ?_⟩
        · simp [first, last, groupRuns, negateRuns]
        · rw [paletteRunWord_append, paletteRunWord_negate]
          dsimp only [first, last]
          rw [groupRuns_one, groupRuns_word, paletteRelationWord, dite_eq_left hj]
        · exact (groupRuns_valid _ le_rfl good (hGroups x j)).append
            (negateRuns_good shift last r good hNeg (groupRuns_valid _ hr good (hGroups x _)))
      · exact ⟨[], by simp, by simp [paletteRunWord, paletteRelationWord, hj], by simp [PaletteRunsValid]⟩
    · exact hUnit e.val.2 e.val.1 _ _
    · let first := groupRuns (group e.val.2 j) 1
      let last := groupRuns (group e.val.1 j) 1
      refine ⟨first ++ negateRuns last, ?_, ?_, ?_⟩
      · simp [first, last, groupRuns, negateRuns]
      · rw [paletteRunWord_append, paletteRunWord_negate]
        simp only [first, last, groupRuns_one, paletteRelationWord]
      · exact (groupRuns_valid _ hr good (hGroups _ j)).append
          (negateRuns_good shift last r good hNeg (groupRuns_valid _ hr good (hGroups _ j)))
  obtain ⟨runs, hLength, hWord, hGood⟩ := hRow row
  cases sign
  · refine ⟨negateRuns runs, ?_, ?_, negateRuns_good shift runs r good hNeg hGood⟩
    · simpa only [negateRuns, List.length_map] using hLength
    · rw [paletteRunWord_negate, hWord]
      rfl
  · exact ⟨runs, hLength, hWord, hGood⟩

end HarmoniousTrees.Compact
