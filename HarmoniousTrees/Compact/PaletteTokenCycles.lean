module

public import HarmoniousTrees.Compact.PaletteRelationWords
public import HarmoniousTrees.Compact.PaletteCycleLibrary

@[expose] public section

/-! Factor each signed catalogue word into cycles, with one switch decision per token. -/

namespace HarmoniousTrees.Compact

open Finset CycleTrades TradeWalk WalkCycles CubeTransfers

variable {I : Type*} [Fintype I] [DecidableEq I] {n r D dim : ℕ} [NeZero n]

theorem exists_palette_token_cycles (hr : 2 ≤ r) (hBase : n < r ^ D)
    (shift : I → ZMod n) (mark : Cube dim → Option I) (fallback : I) (representative : Cube dim → I)
    (group : ∀ x : Cube dim, ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n))) :
    let Token := PaletteTradeToken r D mark
    ∃ cycle : Token → List (List (Edge I (ZMod n))),
      (∀ t, (cycle t).flatten.Perm (realisedWord shift (paletteTokenWord shift mark fallback representative group t) (.inl 0))) ∧
      (∀ t c, c ∈ cycle t → c ≠ [] ∧ (c.map Edge.source).Nodup ∧
        (∃ root, Traces Edge.source Edge.target c root root) ∧ MatchingTrade c ∧ ∀ e ∈ c, e.valid shift) ∧
      ∀ d : I → ℤ, (∑ i, d i) = 0 → (∑ i, (d i : ZMod n) * shift i) = 0 →
        (∀ i, |d i| ≤ ((univ.filter fun x => mark x = some i).card : ℤ)) →
        ∃ selected : Finset Token, ∀ i,
          (∑ t ∈ selected, ((cycle t).map fun c =>
            (entryCount (tradeEntries true c) i : ℤ) - entryCount (tradeEntries false c) i).sum) = d i := by
  classical
  intro Token
  let word := paletteTokenWord shift mark fallback representative group
  have hCycle (t : Token) := closed_palette_word_cycles shift (word t) 0
    (paletteTokenWord_closed shift hBase mark fallback representative group t)
  choose cycle hPerm hValid hCount using hCycle
  refine ⟨cycle, hPerm, hValid, fun d hTotal hDisp hCap => ?_⟩
  obtain ⟨selected, hSelected⟩ :=
    exists_palette_token_selection hr hBase shift mark fallback representative group d hTotal hDisp hCap
  refine ⟨selected, fun i => ?_⟩
  simp_rw [hCount]
  exact hSelected i

theorem selected_token_cycle_sum {Token : Type*} [Fintype Token] [DecidableEq Token]
    (cycles : Token → List (List (Edge I (ZMod n)))) (chosen : Finset Token) (i : I) :
    let C := Σ t, Fin (cycles t).length
    (∑ p : C, if p.1 ∈ chosen then
      (entryCount (tradeEntries true ((cycles p.1).get p.2)) i : ℤ) -
        entryCount (tradeEntries false ((cycles p.1).get p.2)) i else 0) =
      ∑ t ∈ chosen, ((cycles t).map fun c =>
        (entryCount (tradeEntries true c) i : ℤ) - entryCount (tradeEntries false c) i).sum := by
  classical
  intro C
  let eval (c : List (Edge I (ZMod n))) : ℤ :=
    (entryCount (tradeEntries true c) i : ℤ) - entryCount (tradeEntries false c) i
  rw [Fintype.sum_sigma]
  have hList (l : List (List (Edge I (ZMod n)))) : (∑ j : Fin l.length, eval (l.get j)) = (l.map eval).sum := by
    rw [← List.sum_ofFn]
    change (List.ofFn (eval ∘ l.get)).sum = _
    rw [← List.map_ofFn, List.ofFn_get]
  change (∑ t, ∑ j : Fin (cycles t).length, if t ∈ chosen then eval ((cycles t).get j) else 0) =
    ∑ t ∈ chosen, ((cycles t).map eval).sum
  have hEach (t : Token) : (∑ j : Fin (cycles t).length, if t ∈ chosen then eval ((cycles t).get j) else 0) =
      if t ∈ chosen then ((cycles t).map eval).sum else 0 := by
    by_cases ht : t ∈ chosen
    · simpa only [ht, ite_true] using hList (cycles t)
    · simp [ht]
  simp_rw [hEach, ← sum_filter, filter_mem_eq_inter, univ_inter]

end HarmoniousTrees.Compact
