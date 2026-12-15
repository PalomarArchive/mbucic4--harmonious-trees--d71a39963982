module

public import HarmoniousTrees.Compact.PaletteColourBalance
public import HarmoniousTrees.Compact.PaletteMatchAssembly

@[expose] public section

/-! Actual prelabelled and reserved sites leave the same number of live rows and columns. -/

namespace HarmoniousTrees.Compact

open Finset

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {n : ℕ} [NeZero n]

theorem palette_live_inventories (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hN : Fintype.card V = n) (sites : Finset V) (hSites : sites.Nonempty)
    (label : V → ZMod n) (hRainbow : RainbowOn T sites label)
    (hAvoid : reservedColour T sites 1 label ∉ batchOldColours T sites label)
    (parent : {v : V // v ∉ sites} → sites) (hLeaf : ∀ v, IsLeafAt T v.val (parent v).val)
    (type : {v : V // v ∉ sites} → I) (reserve : List (PaletteEntry I (ZMod n))) :
    let usedRows := sites.image label
    let usedColumns := insert (reservedColour T sites 1 label) (batchOldColours T sites label)
    let resRows := (reserve.map PaletteEntry.row).toFinset
    let resCols := (reserve.map PaletteEntry.colour).toFinset
    let rows := univ \ (usedRows ∪ resRows)
    let cols := univ \ (usedColumns ∪ resCols)
    let m := sites.card + reserve.length
    (reserve.map PaletteEntry.row).Nodup → (reserve.map PaletteEntry.colour).Nodup →
    Disjoint usedRows resRows → Disjoint usedColumns resCols →
    rows.card + m = n ∧ cols.card + m = n ∧
    (∑ i, Nat.card {v // type v = i}) = (∑ i, entryCount reserve i) + rows.card ∧
    Disjoint rows resRows ∧ Disjoint cols resCols ∧
    rows ∪ resRows = univ \ usedRows ∧
    cols ∪ resCols = univ.erase (reservedColour T sites 1 label) \ batchOldColours T sites label := by
  classical
  intro usedRows usedColumns resRows resCols rows cols m hR hC hDisjR hDisjC
  have hUsedR : usedRows.card = sites.card := card_image_of_injOn hRainbow.1
  have hUsedC : usedColumns.card = sites.card := by
    change (insert (reservedColour T sites 1 label) (batchOldColours T sites label)).card = sites.card
    rw [card_insert_of_notMem hAvoid]
    exact card_batchOldColours_add_one T hT sites hSites label hRainbow parent hLeaf
  have hResR : resRows.card = reserve.length := by
    change ((reserve.map PaletteEntry.row).toFinset).card = reserve.length
    rw [List.toFinset_card_of_nodup hR, List.length_map]
  have hResC : resCols.card = reserve.length := by
    change ((reserve.map PaletteEntry.colour).toFinset).card = reserve.length
    rw [List.toFinset_card_of_nodup hC, List.length_map]
  have hRow : rows.card + m = n := by
    have h := card_sdiff_add_card_eq_card (subset_univ (usedRows ∪ resRows))
    rw [card_union_of_disjoint hDisjR, hUsedR, hResR, card_univ, ZMod.card] at h
    exact h
  have hCol : cols.card + m = n := by
    have h := card_sdiff_add_card_eq_card (subset_univ (usedColumns ∪ resCols))
    rw [card_union_of_disjoint hDisjC, hUsedC, hResC, card_univ, ZMod.card] at h
    exact h
  have hMass : (∑ i, Nat.card {v // type v = i}) = n - sites.card := by
    let pending : Set V := {v | v ∉ sites}
    let equiv : pending ≃ ↥((univ : Finset V) \ sites) :=
      Equiv.subtypeEquivRight (fun x => by simp [pending])
    simp_rw [Nat.card_eq_fintype_card]
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv type)]
    change Fintype.card pending = _
    rw [Fintype.card_congr equiv, Fintype.card_coe, card_sdiff_of_subset (subset_univ _), card_univ, hN]
  refine ⟨hRow, hCol, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hMass, sum_palette_entry_counts]
    dsimp only [m] at hRow
    omega
  · exact disjoint_left.mpr (fun x hx hr => (mem_sdiff.mp hx).2 (mem_union_right _ hr))
  · exact disjoint_left.mpr (fun x hx hc => (mem_sdiff.mp hx).2 (mem_union_right _ hc))
  · ext x
    have hh : x ∈ resRows → x ∉ usedRows := fun hr hu => disjoint_left.mp hDisjR hu hr
    by_cases hr : x ∈ resRows <;> simp [rows, hr, hh]
  · ext x
    have hh : x ∈ resCols → x ∉ usedColumns := fun hr hu => disjoint_left.mp hDisjC hu hr
    have he : (x ∉ usedColumns) ↔
        (x ≠ reservedColour T sites 1 label ∧ x ∉ batchOldColours T sites label) := by
      simp [usedColumns]
    by_cases hr : x ∈ resCols
    · have hp := he.mp (hh hr)
      simp [hr, hp.1, hp.2]
    · simp [cols, hr, he]

end HarmoniousTrees.Compact
