module

public import HarmoniousTrees.Compact.PaletteCycleLibrary
public import HarmoniousTrees.Compact.ReserveExposure

@[expose] public section

/-! Assemble all translated cycle matchings while preserving disjoint site inventories. -/

namespace HarmoniousTrees.Compact

open Finset CycleTrades WalkCycles TradePlacement

variable {I G : Type*} [AddCommGroup G] [DecidableEq G]

def paletteEntrySite (column : Bool) (entry : PaletteEntry I G) : G :=
  if column then entry.colour else entry.row

def cycleReserveShape (cycle : List (Edge I G)) (column : Bool) : Finset G :=
  ((tradeEntries false cycle).map (paletteEntrySite column)).toFinset

theorem cycleReserveShape_translate (cycle : List (Edge I G)) (column : Bool) (z : G) :
    cycleReserveShape (cycle.map (edgeTranslation z)) column = translated (cycleReserveShape cycle column) z := by
  let move (p : PaletteEntry I G) : PaletteEntry I G := ⟨p.type, p.row + z, p.colour + z⟩
  have hEntries : tradeEntries false (cycle.map (edgeTranslation z)) = (tradeEntries false cycle).map move := by
    induction cycle with
    | nil => rfl
    | cons e es ih =>
      cases e <;>
        simp only [List.map_cons, tradeEntries, Bool.false_eq_true, ite_false, List.filterMap_cons,
          edgeTranslation, negativeEntry, move] at ih ⊢ <;> rw [ih]
  have hList : (tradeEntries false (cycle.map (edgeTranslation z))).map (paletteEntrySite column) =
      ((tradeEntries false cycle).map (paletteEntrySite column)).map (fun x => x + z) := by
    rw [hEntries, List.map_map, List.map_map]
    congr 1
    funext p
    cases column <;> rfl
  rw [cycleReserveShape, hList]
  ext x
  simp only [translated, cycleReserveShape, List.mem_toFinset, List.mem_map, mem_image]

theorem placed_cycle_inventory_nodup {N : ℕ} (cycles : Fin N → List (Edge I G))
    (initial : Bool → Finset G) (column : Bool) (shape : ℕ → Bool → Finset G)
    (hShape : ∀ i, shape i.val = cycleReserveShape (cycles i))
    (history : Fin N → G) (hLegal : legalReserveHistory initial shape N history)
    (shift : I → G)
    (hCycle : ∀ i, ((cycles i).map Edge.source).Nodup)
    (hTrace : ∀ i, ∃ root, Traces Edge.source Edge.target (cycles i) root root)
    (hValid : ∀ i e, e ∈ cycles i → e.valid shift) :
    let placed (i : Fin N) := (cycles i).map (edgeTranslation (history i))
    let entries := (List.finRange N).flatMap (fun i => tradeEntries false (placed i))
    (entries.map (paletteEntrySite column)).Nodup ∧
      Disjoint (entries.map (paletteEntrySite column)).toFinset (initial column) := by
  intro placed entries
  let sites (i : Fin N) := (tradeEntries false (placed i)).map (paletteEntrySite column)
  have hSites (i : Fin N) : (sites i).toFinset = translated (shape i.val column) (history i) := by
    rw [hShape i]
    exact cycleReserveShape_translate (cycles i) column (history i)
  have hTrade (i : Fin N) : MatchingTrade (placed i) := by
    obtain ⟨root, h⟩ := hTrace i
    exact (translated_cycle_trade (history i) shift (cycles i) root h (hCycle i) (hValid i)).1
  have hList : entries.map (paletteEntrySite column) = (List.finRange N).flatMap sites := by
    simp only [entries, List.map_flatMap, sites]
  rw [hList]
  constructor
  · apply List.nodup_flatMap.mpr
    constructor
    · intro i _
      have h := hTrade i
      cases column
      · change ((tradeEntries false (placed i)).map PaletteEntry.row).Nodup
        simpa only [rows_tradeEntries, Bool.false_eq_true, ite_false] using h.negativeRows_nodup
      · change ((tradeEntries false (placed i)).map PaletteEntry.colour).Nodup
        simpa only [colours_tradeEntries, Bool.false_eq_true, ite_false] using h.negativeColumns_nodup
    · exact (List.nodup_finRange N).imp (fun {i q} hne => by
        change (sites i).Disjoint (sites q)
        rw [← List.disjoint_toFinset_iff_disjoint, hSites i, hSites q]
        rcases lt_or_gt_of_ne hne with h | h
        · exact hLegal.disjoint_translates column i q h
        · exact (hLegal.disjoint_translates column q i h).symm)
  · rw [Finset.disjoint_left]
    intro x hx
    obtain ⟨i, _, hMem⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
    have he : x ∈ translated (shape i.val column) (history i) := hSites i ▸ List.mem_toFinset.mpr hMem
    exact Finset.disjoint_left.mp (hLegal.disjoint_initial column i) he

end HarmoniousTrees.Compact
