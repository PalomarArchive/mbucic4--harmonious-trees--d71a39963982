module

public import HarmoniousTrees.Compact.PaletteRoundedMatching
public import HarmoniousTrees.Compact.PaletteCompleteMatching
public import HarmoniousTrees.Compact.PaletteDelta

@[expose] public section

/-! Round the live matrix, switch its discrepancy, and label the physical leaves. -/

namespace HarmoniousTrees.Compact

open Finset CycleTrades

variable {V U I J : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable [Fintype I] [DecidableEq I] [Nonempty I] {n : ℕ} [NeZero n]
variable {shift : I → ZMod n} {row col : U → ZMod n}
variable {Sample : Sum U U → Type*} [∀ z, Fintype (Sample z)]

theorem MarginPathFamily.rainbow_of_rounded_and_reserved (P : MarginPathFamily shift row col Sample)
    (T : SimpleGraph V) [DecidableRel T.Adj] (hCard : Fintype.card V = n)
    (sites : Finset V) (label : V → ZMod n) (hRainbow : RainbowOn T sites label)
    (hAvoid : reservedColour T sites 1 label ∉ batchOldColours T sites label)
    (parent : {v : V // v ∉ sites} → sites) (hLeaf : ∀ v, IsLeafAt T v.val (parent v).val)
    (leafType : {v : V // v ∉ sites} → I) (hLeafType : ∀ v, label (parent v).val = shift (leafType v))
    (hShift : Function.Injective shift) (hRow : Function.Injective row) (hCol : Function.Injective col)
    (catalogue : List J) (cycle : J → List (Edge I (ZMod n)))
    (hCycle : ∀ j ∈ catalogue, MatchingTrade (cycle j) ∧ ∀ e ∈ cycle j, e.valid shift)
    (W : I → ZMod n → ℝ) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hRows : ∀ x, rowMargin W (row x) = 1) (hCols : ∀ y, columnMargin shift W (col y) = 1)
    (hN : 2 ≤ Fintype.card U) {w : ℝ} (hw : 64 ≤ w)
    (hLogN : Real.log (Fintype.card U) ≤ w) (hLogI : Real.log (8 * (Fintype.card I : ℝ)) ≤ w)
    {L : ℕ} (hLpos : 1 ≤ L) (hL : (L : ℝ) ≤ w ^ 2)
    (hLength : ∀ r p, (P.path (.inl r) p).length ≤ L)
    (hUniform : ∀ x, P.rowMass x = (∑ s : U, if row s = x then 1 else 0) / (Fintype.card U : ℝ))
    (hPath : ∀ z p e, e ∈ P.path z p → isLiveEdge (univ.image row) (univ.image col) e)
    (hSupport : ∀ i x, x ∉ liveShiftRows (univ.image row) (univ.image col) (shift i) → W i x = 0)
    (hReserve : ∀ i x, x ∈ liveShiftRows (univ.image row) (univ.image col) (shift i) → μ i / (64 * w) ≤ W i x)
    (hLoad : ∀ i x, (∑ r : U, P.meanLoad (.inl r) i x) ≤ w ^ 2 * μ i) :
    let reserve := paletteSwitch [] catalogue cycle (fun _ => false)
    let q (i : I) := Nat.card {v // leafType v = i}
    let t (i : I) := entryCount reserve i
    let D (i : I) := ⌊(q i : ℝ) / w ^ 24⌋₊
    let resRows := (reserve.map PaletteEntry.row).toFinset
    let resCols := (reserve.map PaletteEntry.colour).toFinset
    (∀ i, w ^ 64 ≤ (q i : ℝ)) → (∀ i, t i ≤ q i) →
    (∀ i, ∑ x, W i x = (q i : ℝ) - t i) →
    (reserve.map PaletteEntry.row).Nodup → (reserve.map PaletteEntry.colour).Nodup →
    Disjoint (univ.image row) resRows → Disjoint (univ.image col) resCols →
    univ.image row ∪ resRows = univ \ sites.image label →
    univ.image col ∪ resCols = univ.erase (reservedColour T sites 1 label) \ batchOldColours T sites label →
    (∀ d : I → ℤ, (∑ i, d i) = 0 → (∑ i, d i • shift i) = 0 → (∀ i, |d i| ≤ (D i : ℤ)) →
      ∃ select : J → Bool, ∀ i, d i = (catalogue.map fun j => if select j then
        (entryCount (tradeEntries true (cycle j)) i : ℤ) - entryCount (tradeEntries false (cycle j)) i
        else 0).sum) →
    ∃ final : V → ZMod n, IsRainbowBijection T final := by
  classical
  intro reserve q t D resRows resCols hQ ht hType hResRows hResCols hDisjRows hDisjCols hAllRows hAllCols hLibrary
  obtain ⟨M, matched, hMatch, hError⟩ := P.round_compact_palette hShift hRow hCol W μ q t hμ hRows hCols
    hType ht hN hw hQ hLogN hLogI hLpos hL hLength hUniform hPath hSupport hReserve hLoad
  obtain ⟨base, _, hBaseRows, hBaseCols, hRowSites, hColSites, hCount, hBase⟩ :=
    exists_palette_matching_entries shift row (col ∘ M) matched hRow (hCol.comp M.injective) hMatch
  have hr : (base.map PaletteEntry.row).toFinset = univ.image row := by
    ext x
    simp only [List.mem_toFinset, hRowSites, mem_image_univ_iff_mem_range]
  have hc : (base.map PaletteEntry.colour).toFinset = univ.image col := by
    ext x
    simp only [List.mem_toFinset, hColSites, mem_image_univ_iff_mem_range, Set.range_comp, Equiv.range_eq_univ,
      Set.image_univ]
  have hInitial : paletteSwitch base catalogue cycle (fun _ => false) = base ++ reserve := rfl
  apply rainbow_of_rounded_palette_inventory T hCard sites label hRainbow hAvoid parent hLeaf shift leafType hLeafType
    base catalogue cycle D hCycle hBase
  · rw [hInitial, List.map_append]
    exact List.nodup_append'.mpr ⟨hBaseRows, hResRows, List.disjoint_toFinset_iff_disjoint.mp (hr.symm ▸ hDisjRows)⟩
  · rw [hInitial, List.map_append]
    exact List.nodup_append'.mpr ⟨hBaseCols, hResCols, List.disjoint_toFinset_iff_disjoint.mp (hc.symm ▸ hDisjCols)⟩
  · rw [hInitial, List.map_append, List.toFinset_append, hr]
    exact hAllRows
  · rw [hInitial, List.map_append, List.toFinset_append, hc]
    exact hAllCols
  · intro i
    have h := hError i
    rw [classCount_eq_type_card, ← hCount i] at h
    have he : |((entryCount base i : ℝ) - ((q i : ℝ) - t i))| =
        |(q i : ℝ) - (entryCount base i + entryCount reserve i : ℝ)| := by
      rw [show (entryCount base i : ℝ) - ((q i : ℝ) - t i) =
        -((q i : ℝ) - (entryCount base i + entryCount reserve i : ℝ)) from by dsimp only [t]; ring, abs_neg]
    rw [he] at h
    have hInt : |(q i : ℤ) - (entryCount base i + entryCount reserve i : ℤ)| ≤ (D i : ℤ) := by exact_mod_cast h
    simpa only [hInitial, entryCount, List.map_append, List.count_append, Int.natCast_add, q] using hInt
  · exact hLibrary

end HarmoniousTrees.Compact
