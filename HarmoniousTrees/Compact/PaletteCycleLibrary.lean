module

public import HarmoniousTrees.Compact.PaletteSwitch
public import HarmoniousTrees.Compact.PaletteWalks

@[expose] public section

/-! Split each closed relation word into independently placeable matching cycles. -/

namespace HarmoniousTrees.Compact

open CycleTrades WalkCycles TradeWalk TradePlacement

variable {G I : Type*} [AddCommGroup G] [DecidableEq I]

omit [AddCommGroup G] in
theorem entryCount_tradeEntries_true (l : List (Edge I G)) (i : I) :
    entryCount (tradeEntries true l) i = (l.filterMap Edge.positiveType).count i := by
  have he : (tradeEntries true l).map PaletteEntry.type = l.filterMap Edge.positiveType := by
    rw [tradeEntries, ite_eq_left rfl, List.map_filterMap]
    apply List.filterMap_congr
    intro e _
    cases e <;> rfl
  rw [entryCount, he]

omit [AddCommGroup G] in
theorem entryCount_tradeEntries_false (l : List (Edge I G)) (i : I) :
    entryCount (tradeEntries false l) i = (l.filterMap Edge.negativeType).count i := by
  have he : (tradeEntries false l).map PaletteEntry.type = l.filterMap Edge.negativeType := by
    rw [tradeEntries, ite_eq_right Bool.false_ne_true, List.map_filterMap]
    apply List.filterMap_congr
    intro e _
    cases e <;> rfl
  rw [entryCount, he]

omit [DecidableEq I] in
theorem realisedWord_signed_types (a : I → G) (w : List (I × I)) (x : G) :
    ((realisedWord a w (.inl x)).filterMap Edge.positiveType = w.map Prod.fst) ∧
      ((realisedWord a w (.inl x)).filterMap Edge.negativeType = w.map Prod.snd) := by
  induction w generalizing x with
  | nil => exact ⟨rfl, rfl⟩
  | cons p rest ih =>
    obtain ⟨i, j⟩ := p
    have h := ih (x + a i - a j)
    refine ⟨?_, ?_⟩
    · simpa only [realisedWord, steps, arcs, List.flatMap_cons, List.cons_append, List.nil_append,
        List.filterMap_cons, Edge.positiveType, List.map_cons] using congrArg (i :: ·) h.1
    · simpa only [realisedWord, steps, arcs, List.flatMap_cons, List.cons_append, List.nil_append,
        List.filterMap_cons, Edge.negativeType, List.map_cons] using congrArg (j :: ·) h.2

private theorem signed_cycle_counts (cycles : List (List (Edge I G))) (i : I) :
    (cycles.map fun c => (entryCount (tradeEntries true c) i : ℤ) - entryCount (tradeEntries false c) i).sum =
      ((cycles.flatten.filterMap Edge.positiveType).count i : ℤ) -
        (cycles.flatten.filterMap Edge.negativeType).count i := by
  induction cycles with
  | nil => simp
  | cons c rest ih =>
    simp only [List.map_cons, List.sum_cons, entryCount_tradeEntries_true, entryCount_tradeEntries_false,
      List.flatten_cons, List.filterMap_append, List.count_append, Int.natCast_add] at ih ⊢
    rw [ih]
    ring

theorem closed_palette_word_cycles (a : I → G) (word : List (I × I)) (x : G) (hClosed : shiftSum a word = 0) :
    ∃ cycles : List (List (Edge I G)),
      cycles.flatten.Perm (realisedWord a word (.inl x)) ∧
      (∀ c ∈ cycles, c ≠ [] ∧ (c.map Edge.source).Nodup ∧
        (∃ root, Traces Edge.source Edge.target c root root) ∧ MatchingTrade c ∧
        ∀ e ∈ c, e.valid a) ∧
      ∀ i, (cycles.map fun c => (entryCount (tradeEntries true c) i : ℤ) -
        entryCount (tradeEntries false c) i).sum = TradeWalk.change word i := by
  have hWalk : LegalPath a x (steps a x word) x := by
    simpa only [hClosed, add_zero] using stepsLegal a x word
  obtain ⟨cycles, hPerm, hCycle⟩ := tradesOfLegalClosedWalk hWalk
  change cycles.flatten.Perm (realisedWord a word (.inl x)) at hPerm
  refine ⟨cycles, hPerm, hCycle, fun i => ?_⟩
  rw [signed_cycle_counts, (hPerm.filterMap _).count_eq, (hPerm.filterMap _).count_eq,
    (realisedWord_signed_types a word x).1, (realisedWord_signed_types a word x).2]
  rfl

theorem translated_cycle_keeps_type_counts (z : G) (shift : I → G) (cycle : List (Edge I G)) (i : I)
    (root : Sum G G) (hTrace : Traces Edge.source Edge.target cycle root root)
    (hNodup : (cycle.map Edge.source).Nodup) (hValid : ∀ e ∈ cycle, e.valid shift) :
    let placed := cycle.map (edgeTranslation z)
    MatchingTrade placed ∧ (∀ e ∈ placed, e.valid shift) ∧
      entryCount (tradeEntries true placed) i = entryCount (tradeEntries true cycle) i ∧
      entryCount (tradeEntries false placed) i = entryCount (tradeEntries false cycle) i := by
  obtain ⟨hTrade, hRules, hPos, hNeg⟩ := translated_cycle_trade z shift cycle root hTrace hNodup hValid
  refine ⟨hTrade, hRules, ?_, ?_⟩
  · simp only [entryCount_tradeEntries_true, hPos]
  · simp only [entryCount_tradeEntries_false, hNeg]

end HarmoniousTrees.Compact
