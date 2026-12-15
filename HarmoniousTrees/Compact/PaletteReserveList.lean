module

public import HarmoniousTrees.Compact.PaletteReserveAccounting
public import HarmoniousTrees.Compact.Segments

@[expose] public section

/-! A catalogue before random translation. Each component has a bounded segment cover,
and each legal placement can implement every allowed correction. -/

namespace HarmoniousTrees.Compact

open Finset CycleTrades WalkCycles TradePlacement

variable {I : Type*} [Fintype I] [DecidableEq I] {n r D : ℕ} [NeZero n]

def PaletteSafeIncrement (n D r : ℕ) (h : ZMod n) : Prop :=
  ∀ j : Fin D, ∀ a b : ZMod n,
    (shiftSegment r a h ∩ shiftSegment r b ((r ^ j.val : ℕ) : ZMod n)).card ≤ 1

theorem PaletteSafeIncrement.neg {h : ZMod n} (hh : PaletteSafeIncrement n D r h) :
    PaletteSafeIncrement n D r (-h) := by
  intro j a b
  rw [shiftSegment_neg]
  exact hh j _ b

theorem palette_safe_zero : PaletteSafeIncrement n D r 0 := by
  intro j a b
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨k,_,hk⟩ := mem_image.mp (mem_inter.mp hx).1
  obtain ⟨l,_,hl⟩ := mem_image.mp (mem_inter.mp hy).1
  rw [← hk, ← hl, smul_zero, smul_zero]

structure PaletteReserveList (shift : I → ZMod n) (q : I → ℕ) (D r : ℕ) (w : ℝ) where
  size : ℕ
  cycles : Fin size → List (Edge I (ZMod n))
  simple : ∀ j, ((cycles j).map Edge.source).Nodup
  closed : ∀ j, ∃ root, Traces Edge.source Edge.target (cycles j) root root
  valid : ∀ j e, e ∈ cycles j → e.valid shift
  length : ∀ j, (cycles j).length ≤ (8 * D + 12) * r
  cover : ∀ j side, ∃ parts : List (ZMod n × ZMod n), parts.length ≤ 8 * D + 8 ∧
    (∀ p ∈ parts, PaletteSafeIncrement n D r p.2) ∧
    ∀ s ∈ cycleReserveShape (cycles j) side, ∃ p ∈ parts, s ∈ shiftSegment r p.1 p.2
  quota : ∀ history i, (entryCount (placedPaletteEntries cycles history) i : ℝ) ≤ (q i : ℝ) / w ^ 21
  correct : ∀ history : Fin size → ZMod n, ∀ d : I → ℤ, (∑ i, d i) = 0 →
    (∑ i, d i • shift i) = 0 → (∀ i, |d i| ≤ (⌊(q i : ℝ) / w ^ 24⌋₊ : ℤ)) →
    ∃ select : Fin size → Bool, ∀ i, d i = ((List.finRange size).map fun j => if select j then
        (entryCount (tradeEntries true (placedPaletteCycles cycles history j)) i : ℤ) -
          entryCount (tradeEntries false (placedPaletteCycles cycles history j)) i
        else 0).sum

namespace PaletteReserveList

variable {shift : I → ZMod n} {q : I → ℕ} {w : ℝ} (R : PaletteReserveList shift q D r w)

theorem placed_trade (history : Fin R.size → ZMod n) (j : Fin R.size) :
    MatchingTrade (placedPaletteCycles R.cycles history j) ∧
      ∀ e ∈ placedPaletteCycles R.cycles history j, e.valid shift := by
  obtain ⟨root,hTr⟩ := R.closed j
  have h := translated_cycle_trade (history j) shift _ root hTr (R.simple j) (R.valid j)
  exact ⟨h.1,h.2.1⟩

theorem placed_inventory (initial : Bool → Finset (ZMod n)) (history : Fin R.size → ZMod n)
    (hLegal : legalReserveHistory initial (reserveCycleShapes R.cycles) R.size history) (side : Bool) :
    let entries := placedPaletteEntries R.cycles history
    (entries.map (paletteEntrySite side)).Nodup ∧
      Disjoint (initial side) (entries.map (paletteEntrySite side)).toFinset := by
  have h := placed_cycle_inventory_nodup R.cycles initial side (reserveCycleShapes R.cycles)
    (reserveCycleShapes_at R.cycles) history hLegal shift R.simple R.closed R.valid
  exact ⟨h.1,h.2.symm⟩

theorem shapes_cover (k : ℕ) (side : Bool) :
    ∃ parts : List (ZMod n × ZMod n), parts.length ≤ 8 * D + 8 ∧
      (∀ p ∈ parts, PaletteSafeIncrement n D r p.2) ∧
      ∀ s ∈ reserveCycleShapes R.cycles k side, ∃ p ∈ parts, s ∈ shiftSegment r p.1 p.2 := by
  by_cases hk : k < R.size
  · simpa only [reserveCycleShapes, dite_eq_left hk] using R.cover ⟨k,hk⟩ side
  · exact ⟨[],by simp,by simp,by simp [reserveCycleShapes,hk]⟩

theorem placement_budget (initial : Bool → Finset (ZMod n)) {b : ℕ}
    (hInitial : ∀ j, (initial j).card ≤ b) (hw : 3 ≤ w)
    (hB : (b : ℝ) ≤ 2 * (n : ℝ) / w ^ 36) (hR : (r : ℝ) ≤ 2 * w)
    (hLarge : 8 * (8 * (D : ℝ) + 12) ≤ w) (hSum : ∑ i, q i ≤ n) :
    let shape := reserveCycleShapes R.cycles
    ∀ k < R.size, 2 * (∑ j, (shape k j).card *
      ((initial j).card + ∑ i ∈ range k, (shape i j).card)) ≤ Fintype.card (ZMod n) := by
  intro shape
  let t := (placedPaletteEntries R.cycles 0).length
  have hT : (t : ℝ) ≤ (n : ℝ) / w ^ 21 :=
    palette_reserve_length_le _ q (by linarith) hSum (R.quota 0)
  have hSpace := (palette_reserve_space hw hB hT hR (L := 8*D+12) (by push_cast; exact hLarge)).2
  apply uniform_reserve_budget initial shape hInitial
    (fun k _ side => reserveCycleShapes_size_le R.cycles R.length k side) (m := t)
  · exact fun side => (reserveCycleShapes_card R.cycles 0 (fun j => (R.placed_trade 0 j).1) side).le
  · rw [ZMod.card]
    exact hSpace

end PaletteReserveList

end HarmoniousTrees.Compact
