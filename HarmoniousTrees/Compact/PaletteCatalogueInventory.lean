module

public import HarmoniousTrees.Compact.PaletteTokenCycles
public import HarmoniousTrees.Compact.PaletteCycleLoad
public import HarmoniousTrees.Compact.PalettePlacedCycles

@[expose] public section

/-! Enumerate the reserve cycles, keeping the common switch decision of each token. -/

namespace HarmoniousTrees.Compact

open Finset CycleTrades WalkCycles TradePlacement

variable {I Token G : Type*} [DecidableEq I] [Fintype Token] [DecidableEq Token]
variable [AddCommGroup G] [DecidableEq G] {N : ℕ}

private theorem finRange_map_sum {B : Type*} [AddCommMonoid B] (f : Fin N → B) :
    ((List.finRange N).map f).sum = ∑ j, f j := by
  rw [← List.ofFn_id, List.map_ofFn, List.sum_ofFn]
  rfl

private theorem list_get_sum {A B : Type*} [AddCommMonoid B] (xs : List A) (f : A → B) :
    (∑ j : Fin xs.length, f (xs.get j)) = (xs.map f).sum := by
  rw [← List.sum_ofFn]
  change (List.ofFn (f ∘ xs.get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]

theorem catalogue_translated_switch (shift : I → G)
    (cycles : Token → List (List (Edge I G)))
    (index : Fin N ≃ (Σ t : Token, Fin (cycles t).length))
    (hCycle : ∀ t c, c ∈ cycles t → (c.map Edge.source).Nodup ∧
      (∃ root, Traces Edge.source Edge.target c root root) ∧ ∀ e ∈ c, e.valid shift)
    (history : Fin N → G) (selected : Finset Token) (i : I) :
    let placed (j : Fin N) := ((cycles (index j).1).get (index j).2).map (edgeTranslation (history j))
    ((List.finRange N).map (fun j => if (index j).1 ∈ selected then
      (entryCount (tradeEntries true (placed j)) i : ℤ) - entryCount (tradeEntries false (placed j)) i
      else 0)).sum =
    ∑ t ∈ selected, ((cycles t).map (fun c =>
      (entryCount (tradeEntries true c) i : ℤ) - entryCount (tradeEntries false c) i)).sum := by
  classical
  intro placed
  rw [finRange_map_sum]
  have hCounts (j : Fin N) :=
    hCycle (index j).1 ((cycles (index j).1).get (index j).2) (List.get_mem _ _)
  have hCongr (j : Fin N) :
      (if (index j).1 ∈ selected then
        (entryCount (tradeEntries true (placed j)) i : ℤ) - entryCount (tradeEntries false (placed j)) i
        else 0) =
      if (index j).1 ∈ selected then
        (entryCount (tradeEntries true ((cycles (index j).1).get (index j).2)) i : ℤ) -
          entryCount (tradeEntries false ((cycles (index j).1).get (index j).2)) i else 0 := by
    obtain ⟨hDistinct, ⟨root, hTrace⟩, hValid⟩ := hCounts j
    have hp := (translated_cycle_keeps_type_counts (history j) shift _ i root hTrace hDistinct hValid).2.2
    simp only [placed, hp.1, hp.2]
  simp_rw [hCongr]
  let changeOn (c : List (Edge I G)) : ℤ :=
    (entryCount (tradeEntries true c) i : ℤ) - entryCount (tradeEntries false c) i
  let evaluate (c : Σ t : Token, Fin (cycles t).length) : ℤ :=
    if c.1 ∈ selected then changeOn ((cycles c.1).get c.2) else 0
  change (∑ j, evaluate (index j)) = ∑ t ∈ selected, ((cycles t).map changeOn).sum
  rw [Fintype.sum_equiv index _ evaluate (fun _ => rfl), Fintype.sum_sigma]
  have hEvery (t : Token) :
      (∑ j : Fin (cycles t).length, evaluate ⟨t, j⟩) =
        if t ∈ selected then ((cycles t).map changeOn).sum else 0 := by
    by_cases ht : t ∈ selected
    · simpa only [evaluate, ht, ite_true] using list_get_sum (cycles t) changeOn
    · simp [evaluate, ht]
  simp_rw [hEvery, ← sum_filter, filter_mem_eq_inter, univ_inter]

theorem catalogue_translated_type_load_le (shift : I → G)
    (word : Token → List (I × I)) (cycles : Token → List (List (Edge I G)))
    (index : Fin N ≃ (Σ t : Token, Fin (cycles t).length))
    (hPerm : ∀ t, (cycles t).flatten.Perm (realisedWord shift (word t) (.inl 0)))
    (hCycle : ∀ t c, c ∈ cycles t → (c.map Edge.source).Nodup ∧
      (∃ root, Traces Edge.source Edge.target c root root) ∧ ∀ e ∈ c, e.valid shift)
    (history : Fin N → G) (i : I) :
    let placed (j : Fin N) := ((cycles (index j).1).get (index j).2).map (edgeTranslation (history j))
    entryCount (paletteSwitch [] (List.finRange N) placed (fun _ => false)) i ≤
      ∑ t, wordOccurrences (word t) i := by
  classical
  intro placed
  have hAppend (a b : List (PaletteEntry I G)) : entryCount (a ++ b) i = entryCount a i + entryCount b i := by
    simp only [entryCount, List.map_append, List.count_append]
  have hList (l : List (Fin N)) :
      entryCount (l.flatMap (fun j => tradeEntries false (placed j))) i =
        (l.map fun j => entryCount (tradeEntries false (placed j)) i).sum := by
    induction l with
    | nil => rfl
    | cons j js ih => simp only [List.flatMap_cons, hAppend, ih, List.map_cons, List.sum_cons]
  change entryCount ((List.finRange N).flatMap (fun j => tradeEntries false (placed j))) i ≤ _
  rw [hList, finRange_map_sum]
  have hKeep (j : Fin N) :
      entryCount (tradeEntries false (placed j)) i =
        entryCount (tradeEntries false ((cycles (index j).1).get (index j).2)) i := by
    obtain ⟨hDistinct, ⟨root, hTrace⟩, hValid⟩ :=
      hCycle (index j).1 ((cycles (index j).1).get (index j).2) (List.get_mem _ _)
    exact (translated_cycle_keeps_type_counts (history j) shift _ i root hTrace hDistinct hValid).2.2.2
  simp_rw [hKeep]
  let load (c : List (Edge I G)) := entryCount (tradeEntries false c) i
  let evaluate (c : Σ t : Token, Fin (cycles t).length) := load ((cycles c.1).get c.2)
  change (∑ j, evaluate (index j)) ≤ _
  rw [Fintype.sum_equiv index _ evaluate (fun _ => rfl), Fintype.sum_sigma]
  apply sum_le_sum
  intro t _
  change (∑ j : Fin (cycles t).length, load ((cycles t).get j)) ≤ _
  rw [list_get_sum]
  exact closed_word_first_matching_load_le shift (word t) 0 (cycles t) (hPerm t) i

end HarmoniousTrees.Compact
