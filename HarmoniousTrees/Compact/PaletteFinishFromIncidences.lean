module

public import HarmoniousTrees.Compact.PalettePathsFromIncidences
public import HarmoniousTrees.Compact.PaletteWeightsFromPaths
public import HarmoniousTrees.Compact.PaletteRoundAndSwitch
public import HarmoniousTrees.Compact.PaletteLiveInventory
public import HarmoniousTrees.Compact.PalettePathThreshold

@[expose] public section

/-! Finish the actual tree from the two segment inequalities and a disjoint reserve. -/

namespace HarmoniousTrees.Compact

open Finset CycleTrades

variable {n D M r : ℕ} [NeZero n] [Nonempty (Fin D)] [Nonempty (Fin M)]
variable {V I J : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [Nonempty I]

private theorem live_set_equivalence (rows cols : Finset (ZMod n)) (hc : rows.card = cols.card) :
    ∃ col : rows → ZMod n, Function.Injective col ∧
      (univ : Finset rows).image Subtype.val = rows ∧ (univ : Finset rows).image col = cols := by
  classical
  let e : rows ≃ cols := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hc)
  refine ⟨Subtype.val ∘ e, Subtype.val_injective.comp e.injective, ?_, ?_⟩
  · ext x
    simp
  · ext x
    simp only [mem_image, mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨v,rfl⟩
      exact (e v).property
    · intro hx
      exact ⟨e.symm ⟨x,hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩

set_option maxHeartbeats 900000 in
theorem rainbow_of_palette_incidences (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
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
    (catalogue : List J) (cycle : J → List (Edge I (ZMod n)))
    (hCycle : ∀ j ∈ catalogue, MatchingTrade (cycle j) ∧ ∀ e ∈ cycle j, e.valid shift) :
    let μ := (palettePathTypeLaw slot).weight
    let q (i : I) := Nat.card {v // leafType v = i}
    let reserve := paletteSwitch [] catalogue cycle (fun _ => false)
    let t (i : I) := entryCount reserve i
    let usedRows := sites.image label
    let usedCols := insert (reservedColour T sites 1 label) (batchOldColours T sites label)
    let resRows := (reserve.map PaletteEntry.row).toFinset
    let resCols := (reserve.map PaletteEntry.colour).toFinset
    let rows := univ \ (usedRows ∪ resRows)
    let cols := univ \ (usedCols ∪ resCols)
    (∀ i, w ^ 64 ≤ (q i : ℝ)) → (∀ i, (n : ℝ) * μ i / (16 * w) ≤ q i) →
    (∀ i, (t i : ℝ) ≤ (q i : ℝ) / w ^ 21) →
    ((sites.card + reserve.length : ℕ) : ℝ) ≤ (n : ℝ) / w ^ 20 →
    (reserve.map PaletteEntry.row).Nodup → (reserve.map PaletteEntry.colour).Nodup →
    Disjoint usedRows resRows → Disjoint usedCols resCols →
    (∀ d : I → ℤ, (∑ i, d i) = 0 → (∑ i, d i • shift i) = 0 →
      (∀ i, |d i| ≤ (⌊(q i : ℝ) / w ^ 24⌋₊ : ℤ)) →
      ∃ select : J → Bool, ∀ i, d i = (catalogue.map fun j => if select j then
        (entryCount (tradeEntries true (cycle j)) i : ℤ) - entryCount (tradeEntries false (cycle j)) i
        else 0).sum) →
    (∀ j : Fin D, ∀ x, ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n),
      (if y ∈ rows then shiftAverage shift μ (deletedSiteIndicator cols) y else 0) ≤ δ) →
    (∀ j : Fin D, ∀ x, ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n),
      shiftAverage (fun i => -shift i) μ (deletedSiteIndicator rows) y ≤ δ) →
    ∃ final : V → ZMod n, IsRainbowBijection T final := by
  classical
  intro μ q reserve t usedRows usedCols resRows resCols rows cols
    hQ hQuota hTrade hSparse hR hC hDR hDC hLibrary hU hV
  let m := sites.card + reserve.length
  have hw := budget.w_large
  have hn := budget.n_large
  obtain ⟨hRows,hCols,hSlots,hDisjR,hDisjC,hUnionR,hUnionC⟩ :=
    palette_live_inventories T hT hCard sites hSites label hRainbow hAvoid parent hLeaf
      leafType reserve hR hC hDR hDC
  change rows.card + m = n at hRows
  change cols.card + m = n at hCols
  have hSize : Fintype.card ↥rows + m = n := by rwa [Fintype.card_coe]
  have hN : 2 ≤ Fintype.card ↥rows := by
    have hPow : 2 ≤ w ^ 20 := calc
      _ ≤ w := by linarith
      _ = w ^ (1 : ℕ) := (pow_one w).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith : 1 ≤ w) (by decide : 1 ≤ 20)
    have hHalf : (m : ℝ) ≤ (n : ℝ) / 2 :=
      hSparse.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hPow)
    have hTwice : m * 2 ≤ n := by exact_mod_cast (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp hHalf
    omega
  letI : Nonempty ↥rows := Fintype.card_pos_iff.mp (by omega)
  let row : rows → ZMod n := Subtype.val
  have hRow : Function.Injective row := Subtype.val_injective
  obtain ⟨col,hCol,hImgR,hImgC⟩ := live_set_equivalence rows cols (by omega)
  change univ.image row = rows at hImgR
  have hPoint := budget.deficit m hSparse
  have hReal : (n : ℝ) - m = Fintype.card ↥rows := by
    have h : (Fintype.card ↥rows : ℝ) + m = n := by exact_mod_cast hSize
    linarith
  rw [hReal] at hPoint
  obtain ⟨Sample,finite,P,hLen,hPath,hMass,hUnit,hCap,hTotal⟩ :=
    exists_palette_paths_of_segment_bounds shift hr hBase slot hStep row col hRow hCol
      hSize budget.nonneg budget.survival hPoint budget.load
      (by rw [hImgR,hImgC]; exact hU) (by rw [hImgR]; exact hV)
  have hμ := (palettePathTypeLaw slot).nonnegative
  obtain ⟨W,hWR,hWC,hWT,hWS,hReserve⟩ := P.exists_compact_weights_of_path_bounds hRow hCol hPath μ hμ
    (palettePathTypeLaw slot).total hw (m := m) (by rw [ZMod.card]; exact hSize)
    (by rw [ZMod.card]; exact hSparse) q t (by rw [Fintype.card_coe]; exact hSlots)
    (by rw [ZMod.card]; exact hQuota) hTrade hUnit hCap hTotal
  have ht (i : I) : t i ≤ q i := by
    have h := (hTrade i).trans (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ (by linarith : 1 ≤ w)))
    exact_mod_cast h
  have hLogN : Real.log (Fintype.card ↥rows) ≤ w := by
    refine (Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < Fintype.card ↥rows)) ?_).trans budget.log_bound
    exact_mod_cast (show Fintype.card ↥rows ≤ 8 * n by omega)
  have hLogI : Real.log (8 * (Fintype.card I : ℝ)) ≤ w := by
    have hI := Fintype.card_le_of_injective shift hShift
    rw [ZMod.card] at hI
    have hI₀ := Fintype.card_pos (α := I)
    refine (Real.log_le_log (by positivity) ?_).trans budget.log_bound
    gcongr
  have hLoad (i : I) (x : ZMod n) :
      ∑ s, P.meanLoad (.inl s) i x ≤ w ^ 2 * μ i := by
    refine le_trans (le_add_of_nonneg_right ?_) (hUnit i x)
    exact sum_nonneg (fun s _ => (abs_nonneg _).trans (P.abs_meanContribution_le (.inr s) i x))
  exact P.rainbow_of_rounded_and_reserved T hCard sites label hRainbow hAvoid parent hLeaf
    leafType hLeafType hShift hRow hCol catalogue cycle hCycle W μ hμ hWR hWC hN hw hLogN hLogI
    (by unfold paletteJoinedLength; omega) budget.length (fun s => hLen (.inl s)) hMass
    hPath hWS hReserve hLoad hQ ht hWT hR hC (by rw [hImgR]; exact hDisjR)
    (by rw [hImgC]; exact hDisjC) (by rw [hImgR]; exact hUnionR)
    (by rw [hImgC]; exact hUnionC) hLibrary

end HarmoniousTrees.Compact
