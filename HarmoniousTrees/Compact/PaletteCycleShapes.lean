module

public import HarmoniousTrees.Compact.PalettePlacedCycles
public import HarmoniousTrees.Compact.PaletteRelationRuns

@[expose] public section

/-! Simple cycles inherit the geometric cover of their source words. -/

namespace HarmoniousTrees.Compact

open Finset CycleTrades TradeWalk CubeTransfers

variable {I : Type*} [DecidableEq I] {n r D dim : ℕ} [NeZero n]

theorem mem_cycleReserveShape_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    (cycle : List (Edge I G)) (column : Bool) (s : G) :
    s ∈ cycleReserveShape cycle column ↔
      ∃ e ∈ cycle, ∃ p, negativeEntry e = some p ∧ paletteEntrySite column p = s := by
  simp only [cycleReserveShape, List.mem_toFinset, List.mem_map, tradeEntries,
    Bool.false_eq_true, ite_false, List.mem_filterMap]
  constructor
  · rintro ⟨p, ⟨e, he, hp⟩, hs⟩
    exact ⟨e, he, p, hp, hs⟩
  · rintro ⟨e, he, p, hp, hs⟩
    exact ⟨p, ⟨e, he, hp⟩, hs⟩

private theorem reserveSite_traversal {G : Type*} [AddCommGroup G]
    (e : Edge I G) (p : PaletteEntry I G) (column : Bool) (h : negativeEntry e = some p) :
    paletteEntrySite column p = if column then traversalColumn e else traversalRow e := by
  cases e
  · simp [negativeEntry] at h
  · cases h
    cases column <;> rfl

theorem cycleReserveShape_segments (shift : I → ZMod n) (hr : 0 < r)
    (input representative : Cube dim → I)
    (group : ∀ x : Cube dim, ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n)))
    (good : ZMod n → Prop) (hNeg : ∀ d, good d → good (-d))
    (hGroups : ∀ x j, good (shift (group x j).y - shift (group x j).x) ∧
      good (shift (group x j).w - shift (group x j).z))
    (row : PaletteRelationRow dim D) (sign column : Bool) (cycle : List (Edge I (ZMod n)))
    (hSub : ∀ e ∈ cycle, e ∈ realisedWord shift
      (signedPaletteRelationWord shift input representative group row sign) (.inl 0)) :
    ∃ cover : List (ZMod n × ZMod n), cover.length ≤ 8 * D + 8 ∧
      (∀ p ∈ cover, p.2 = 0 ∨ good p.2) ∧
      ∀ s ∈ cycleReserveShape cycle column, ∃ p ∈ cover, s ∈ shiftSegment r p.1 p.2 := by
  obtain ⟨runs, hLen, hWord, hRuns⟩ :=
    signedPaletteRelationWord_runs shift hr input representative group good hNeg hGroups row sign
  obtain ⟨rows, cols, hRows, hCols, hGood, hCover⟩ :=
    paletteRunWord_segments shift runs 0 r good (fun u h => (hRuns u h).1) (fun u h => (hRuns u h).2)
  have hEdge (s : ZMod n) (hs : s ∈ cycleReserveShape cycle column) :
      ∃ e ∈ realisedWord shift (paletteRunWord runs) (.inl 0),
        s = if column then traversalColumn e else traversalRow e := by
    obtain ⟨e, he, p, hp, rfl⟩ := (mem_cycleReserveShape_iff cycle column s).mp hs
    refine ⟨e, ?_, reserveSite_traversal e p column hp⟩
    rw [hWord]
    exact hSub e he
  cases column
  · refine ⟨rows, by omega, fun p hp => hGood p (List.mem_append_left _ hp), ?_⟩
    intro s hs
    obtain ⟨e, he, rfl⟩ := hEdge s hs
    exact (hCover e he).1
  · refine ⟨cols, by omega, fun p hp => hGood p (List.mem_append_right _ hp), ?_⟩
    intro s hs
    obtain ⟨e, he, rfl⟩ := hEdge s hs
    exact (hCover e he).2

end HarmoniousTrees.Compact
