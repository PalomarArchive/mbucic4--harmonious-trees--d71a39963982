module

public import HarmoniousTrees.Compact.PaletteCycleLibrary
public import HarmoniousTrees.Compact.PaletteTradeLoad

@[expose] public section

/-! Splitting and independently translating a word preserves its total load. -/

namespace HarmoniousTrees.Compact

open CycleTrades TradePlacement

variable {I G : Type*} [DecidableEq I] [AddCommGroup G]

private theorem cycleListLoad (cycles : List (List (Edge I G))) (i : I) :
    (cycles.map (fun c => entryCount (tradeEntries true c) i + entryCount (tradeEntries false c) i)).sum =
      (cycles.flatten.filterMap Edge.positiveType).count i + (cycles.flatten.filterMap Edge.negativeType).count i := by
  induction cycles with
  | nil => simp
  | cons c rest ih =>
    simp only [List.map_cons, List.sum_cons, entryCount_tradeEntries_true, entryCount_tradeEntries_false,
      List.flatten_cons, List.filterMap_append, List.count_append] at ih ⊢
    rw [ih]
    omega

theorem closed_word_cycle_load (shift : I → G) (word : List (I × I)) (x : G)
    (cycles : List (List (Edge I G))) (hPerm : cycles.flatten.Perm (realisedWord shift word (.inl x)))
    (i : I) :
    (cycles.map (fun c => entryCount (tradeEntries true c) i + entryCount (tradeEntries false c) i)).sum =
      wordOccurrences word i := by
  rw [cycleListLoad, (hPerm.filterMap _).count_eq, (hPerm.filterMap _).count_eq,
    (realisedWord_signed_types shift word x).1, (realisedWord_signed_types shift word x).2]
  rfl

theorem closed_word_first_matching_load_le (shift : I → G) (word : List (I × I)) (x : G)
    (cycles : List (List (Edge I G))) (hPerm : cycles.flatten.Perm (realisedWord shift word (.inl x))) (i : I) :
    (cycles.map (fun c => entryCount (tradeEntries false c) i)).sum ≤ wordOccurrences word i := by
  rw [← closed_word_cycle_load shift word x cycles hPerm i]
  clear hPerm
  induction cycles with
  | nil => simp
  | cons c rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (Nat.le_add_left _ _) ih

end HarmoniousTrees.Compact
