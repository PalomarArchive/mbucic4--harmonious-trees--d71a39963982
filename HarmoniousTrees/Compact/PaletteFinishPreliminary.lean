module

public import HarmoniousTrees.Compact.PaletteFinishFromIncidences
public import HarmoniousTrees.Compact.PaletteReserveTail

@[expose] public section

/-! A preliminary labelling, a catalogue and bounds on the preliminary deletions suffice. -/

namespace HarmoniousTrees.Compact

open Finset CycleTrades

variable {n D M r : ℕ} [NeZero n] [Nonempty (Fin D)] [Nonempty (Fin M)]
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [Nonempty I]

set_option maxHeartbeats 900000 in
theorem rainbow_of_palette_preliminary (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hCard : Fintype.card V = n) (sites : Finset V) (hSites : sites.Nonempty)
    (label : V → ZMod n) (hRainbow : RainbowOn T sites label)
    (hAvoid : reservedColour T sites 1 label ∉ batchOldColours T sites label)
    (parent : {v : V // v ∉ sites} → sites) (hLeaf : ∀ v, IsLeafAt T v.val (parent v).val)
    (shift : I → ZMod n) (leafType : {v : V // v ∉ sites} → I)
    (hLeafType : ∀ v, label (parent v).val = shift (leafType v))
    (hShift : Function.Injective shift)
    (slot : Fin D × Fin M × Fin 4 ↪ I) (hr : 0 < r) (hBase : n ≤ r ^ D)
    (hStep : ∀ (j : Fin D) (k : Fin M),
      (shift (slot (j,k,1)) - shift (slot (j,k,0))) + (shift (slot (j,k,3)) - shift (slot (j,k,2))) =
        ((r ^ j.val : ℕ) : ZMod n))
    {w δ : ℝ} (budget : PalettePathBudget n D r w δ)
    (R : PaletteReserveList shift (fun i => Nat.card {v // leafType v = i}) D r w)
    (hw : 3 ≤ w) (hLog : 1 ≤ Real.log w) (hn : 2 * D < n ^ 2)
    (hb : (sites.card : ℝ) ≤ 2 * (n : ℝ) / w ^ 36)
    (hR : (r : ℝ) ≤ 2 * w) (hLarge : 8 * (8 * (D : ℝ) + 12) ≤ w)
    {H B ε : ℝ} (hH : 0 < H) (hB : 0 < B)
    (hBound : ε + paletteReserveBound n D r w B H ≤ δ) :
    let μ := (palettePathTypeLaw slot).weight
    let q (i : I) := Nat.card {v // leafType v = i}
    let usedRows := sites.image label
    let usedCols := insert (reservedColour T sites 1 label) (batchOldColours T sites label)
    (∀ i, w ^ 64 ≤ (q i : ℝ)) → (∀ i, (n : ℝ) * μ i / (16 * w) ≤ q i) →
    (∀ i, μ i ≤ H) →
    (∀ j : Fin D, ∀ h x, (((univ : Finset I).image shift ∩
      paletteDifferenceProbe r ((r ^ j.val : ℕ) : ZMod n) h x).card : ℝ) ≤ B) →
    (∀ j : Fin D, ∀ x, (∑ y ∈ paletteSegmentAt n r j x, if y ∈ usedRows then 0 else
      shiftAverage shift μ (fun z => if z ∈ usedCols then 1 else 0) y) ≤ ε) →
    (∀ j : Fin D, ∀ x, (∑ y ∈ paletteSegmentAt n r j x,
      shiftAverage (fun i => -shift i) μ (fun z => if z ∈ usedRows then 1 else 0) y) ≤ ε) →
    ∃ final : V → ZMod n, IsRainbowBijection T final := by
  classical
  intro μ q usedRows usedCols hQ hQuota hWeight hOcc hRow hCol
  let initial (side : Bool) := if side then usedCols else usedRows
  have hInitial (side : Bool) : (initial side).card ≤ sites.card := by
    cases side
    · exact card_image_le
    · change (insert (reservedColour T sites 1 label) (batchOldColours T sites label)).card ≤ sites.card
      rw [card_insert_of_notMem hAvoid]
      exact (card_batchOldColours_add_one T hT sites hSites label hRainbow parent hLeaf).le
  have hSum : ∑ i, q i ≤ n := by
    let pending : Set V := {v | v ∉ sites}
    let equiv : pending ≃ ↥((univ : Finset V) \ sites) :=
      Equiv.subtypeEquivRight (fun x => by simp [pending])
    unfold q
    simp_rw [Nat.card_eq_fintype_card]
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv leafType)]
    change Fintype.card pending ≤ _
    rw [Fintype.card_congr equiv, Fintype.card_coe, card_sdiff_of_subset (subset_univ _), card_univ, hCard]
    exact Nat.sub_le _ _
  have hμ := (palettePathTypeLaw slot).nonnegative
  obtain ⟨history,hLegal,hScore⟩ := R.exists_good_translation initial hInitial hw hb hR hLarge hSum
    hLog hn hShift μ hμ (palettePathTypeLaw slot).total hH hB hWeight hOcc
  let reserve := placedPaletteEntries R.cycles history
  let rows := (reserve.map PaletteEntry.row).toFinset
  let cols := (reserve.map PaletteEntry.colour).toFinset
  have hLength : (reserve.length : ℝ) ≤ (n : ℝ) / w ^ 21 :=
    palette_reserve_length_le reserve q (by linarith) hSum (R.quota history)
  have hSpace := (palette_reserve_space hw hb hLength hR (L := 8 * D + 12) (by push_cast; exact hLarge)).1
  have hInvR := R.placed_inventory initial history hLegal false
  have hInvC := R.placed_inventory initial history hLegal true
  refine rainbow_of_palette_incidences T hT hCard sites hSites label hRainbow hAvoid parent hLeaf shift
    leafType hLeafType hShift slot hr hBase hStep budget (List.finRange R.size)
    (placedPaletteCycles R.cycles history) (fun j _ => R.placed_trade history j) hQ hQuota
    (R.quota history) hSpace hInvR.1 hInvC.1 hInvR.2 hInvC.2 (R.correct history) ?_ ?_
  · intro j x
    exact (palette_row_union_le shift μ hμ (paletteSegmentAt n r j x) usedRows usedCols rows cols).trans
      ((add_le_add (hRow j x) (hScore true j x)).trans hBound)
  · intro j x
    exact (palette_column_union_le shift μ hμ (paletteSegmentAt n r j x) usedRows rows).trans
      ((add_le_add (hCol j x) (hScore false j x)).trans hBound)

end HarmoniousTrees.Compact
