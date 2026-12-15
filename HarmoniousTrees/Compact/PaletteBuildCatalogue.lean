module

public import HarmoniousTrees.Compact.PaletteReserveList
public import HarmoniousTrees.Compact.PaletteCatalogueQuota
public import HarmoniousTrees.Compact.PaletteCatalogueInventory
public import HarmoniousTrees.Compact.PaletteCycleShapes

@[expose] public section

/-! Build the finite reserve of simple cycles for all bounded discrepancies at once. -/

namespace HarmoniousTrees.Compact

open Finset CycleTrades WalkCycles CubeTransfers TradePlacement

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {n r D M : ℕ}
variable [NeZero n] [Nonempty (Fin D)] [Nonempty (Fin M)]

set_option maxHeartbeats 1200000 in
theorem exists_palette_reserve_list (shift : I → ZMod n) (slot : Fin D × Fin M × Fin 4 ↪ I)
    (hr : 2 ≤ r) (hBase : n < r ^ D)
    (hStep : ∀ (j : Fin D) (k : Fin M),
      (shift (slot (j,k,1)) - shift (slot (j,k,0))) + (shift (slot (j,k,3)) - shift (slot (j,k,2))) =
        ((r ^ j.val : ℕ) : ZMod n))
    (hSafe : ∀ (j : Fin D) (k : Fin M),
      PaletteSafeIncrement n D r (shift (slot (j,k,1)) - shift (slot (j,k,0))) ∧
      PaletteSafeIncrement n D r (shift (slot (j,k,3)) - shift (slot (j,k,2))))
    {w : ℝ} (hw : 2 ≤ w) (q : I → ℕ) (hQ : ∀ i, w ^ 64 ≤ (q i : ℝ))
    (hSum : ∑ i, q i ≤ n)
    (hPath : ∀ i, (n : ℝ) * (palettePathTypeLaw slot).weight i / (16 * w) ≤ q i)
    (hCost : ∀ H ≤ n, paletteCatalogueFactor D * (r : ℝ) * ((Nat.log 2 H : ℝ) + 2) ≤ w ^ 2 / 64) :
    Nonempty (PaletteReserveList shift q D r w) := by
  classical
  have hr₀ : 0 < r := by omega
  obtain ⟨dim,mark,fallback,rep,choose,hMark,hLoad⟩ :=
    exists_budgeted_palette_words shift slot hr₀ hStep hw q hQ hSum hPath hCost
  let groups := paletteReserveDigitGroups shift slot hStep choose
  let Token := PaletteTradeToken r D mark
  let word := paletteTokenWord shift mark fallback rep groups
  obtain ⟨cycles,hPerm,hCycle,hCorrect⟩ :=
    exists_palette_token_cycles hr hBase shift mark fallback rep groups
  let Index := Σ t : Token, Fin (cycles t).length
  let N := Fintype.card Index
  let index : Fin N ≃ Index := (Fintype.equivFin Index).symm
  let raw (j : Fin N) := (cycles (index j).1).get (index j).2
  have hMember (j : Fin N) : raw j ∈ cycles (index j).1 := List.get_mem _ _
  have hAll (t : Token) (c) (hc : c ∈ cycles t) :
      (c.map Edge.source).Nodup ∧ (∃ root, Traces Edge.source Edge.target c root root) ∧
      ∀ e ∈ c, e.valid shift := by
    obtain ⟨_,hs,ht,_,hv⟩ := hCycle t c hc
    exact ⟨hs,ht,hv⟩
  have hRaw (j : Fin N) := hAll (index j).1 _ (hMember j)
  refine ⟨⟨N,raw,fun j => (hRaw j).1,fun j => (hRaw j).2.1,fun j => (hRaw j).2.2,
    ?_,?_,?_,?_⟩⟩
  · intro j
    let tok := (index j).1
    have hWord : (word tok).length ≤ (4 * D + 6) * r :=
      signedPaletteRelationWord_length_le shift hr₀ (fun x => (mark x).getD fallback) rep groups tok.1 tok.2.2
    calc
      _ ≤ (cycles tok).flatten.length := (List.sublist_flatten_of_mem (hMember j)).length_le
      _ = (realisedWord shift (word tok) (.inl 0)).length := (hPerm tok).length_eq
      _ = 2 * (word tok).length := realisedWord_length ..
      _ ≤ 2 * ((4 * D + 6) * r) := Nat.mul_le_mul_left 2 hWord
      _ = _ := by ring
  · intro j side
    let tok := (index j).1
    have hSub (e) (he : e ∈ raw j) : e ∈ realisedWord shift (word tok) (.inl 0) :=
      (hPerm tok).mem_iff.mp (List.mem_flatten.mpr ⟨raw j,hMember j,he⟩)
    obtain ⟨parts,hLen,hGood,hCover⟩ := cycleReserveShape_segments shift hr₀
      (fun x => (mark x).getD fallback) rep groups (PaletteSafeIncrement n D r)
      (fun _ hh => hh.neg) (fun x k => hSafe k (choose x)) tok.1 tok.2.2 side (raw j) hSub
    refine ⟨parts,hLen,fun p hp => ?_,hCover⟩
    rcases hGood p hp with hz | h
    · rw [hz]
      exact palette_safe_zero
    · exact h
  · intro history i
    have h := catalogue_translated_type_load_le shift word cycles index hPerm hAll history i
    exact (Nat.cast_le.mpr h).trans (hLoad i)
  · intro history d hTotal hDisp hCap
    have hD : (∑ i, (d i : ZMod n) * shift i) = 0 := by
      simpa only [zsmul_eq_mul] using hDisp
    obtain ⟨selected,hSel⟩ := hCorrect d hTotal hD (fun i => by rw [hMark]; exact hCap i)
    refine ⟨fun j => decide ((index j).1 ∈ selected),fun i => ?_⟩
    have h := catalogue_translated_switch shift cycles index hAll history selected i
    simpa only [decide_eq_true_eq, placedPaletteCycles, raw] using ((h.trans (hSel i)).symm)

end HarmoniousTrees.Compact
