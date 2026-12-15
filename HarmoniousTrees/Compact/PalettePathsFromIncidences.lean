module

public import HarmoniousTrees.Compact.PaletteMarginPaths
public import HarmoniousTrees.Compact.PaletteDrawCount
public import HarmoniousTrees.Compact.PaletteSourceLoad

@[expose] public section

/-! The actual digit model supplies all three load estimates from the segment incidence bounds. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact CycleTrades

universe u v

variable {n D M : ℕ} [NeZero n] {I : Type u} {U : Type v}
variable [Fintype I] [DecidableEq I] [Fintype U] [Nonempty U] [Nonempty (Fin D)] [Nonempty (Fin M)]

theorem paletteRaw_group_total_load_le (shift : I → ZMod n) {r : ℕ} (hr : 0 < r)
    (slot : Fin D × Fin M × Fin 4 ↪ I)
    (hStep : ∀ (j : Fin D) (k : Fin M),
      (shift (slot (j, k, 1)) - shift (slot (j, k, 0))) + (shift (slot (j, k, 3)) - shift (slot (j, k, 2))) =
        ((r ^ j.val : ℕ) : ZMod n))
    (forward : Bool) (s : ZMod n) (i : I) :
    let initial := palettePathTypeLaw slot
    let groups := FiniteLaw.product (fun _ : Fin D => FiniteLaw.uniform (Fin M))
    let pick := paletteDigitGroups shift r slot hStep
    (∑ x, (paletteDrawLaw initial groups).expect (fun p =>
      pathLoad (realisedWord shift (paletteDrawWord shift r D pick p) (sideVertex forward s)) i x)) ≤
      (2 + 16 * (D : ℝ) ^ 2) * (r + 1) * initial.weight i := by
  intro initial groups pick
  have h := paletteDraw_total_load_le shift hr initial groups pick forward s i
  dsimp only at h
  refine h.trans ?_
  have hCount := paletteDigitGroups_expected_count_le shift r slot hStep forward i
  dsimp only at hCount
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hCount (Nat.cast_nonneg r))).trans ?_
  have hμ := initial.nonnegative i
  have he :
      (2 + 16 * (D : ℝ) ^ 2) * (r + 1) * initial.weight i -
        (2 * initial.weight i + r * (16 * (D : ℝ) ^ 2 * initial.weight i)) =
        2 * r * initial.weight i + 16 * (D : ℝ) ^ 2 * initial.weight i := by ring
  apply sub_nonneg.mp
  rw [he]
  positivity

theorem exists_palette_paths_of_segment_bounds (shift : I → ZMod n) {r : ℕ}
    (hr : 0 < r) (hBase : n ≤ r ^ D)
    (slot : Fin D × Fin M × Fin 4 ↪ I)
    (hStep : ∀ (j : Fin D) (k : Fin M),
      (shift (slot (j, k, 1)) - shift (slot (j, k, 0))) + (shift (slot (j, k, 3)) - shift (slot (j, k, 2))) =
        ((r ^ j.val : ℕ) : ZMod n))
    (row col : U → ZMod n) (hRow : Function.Injective row) (hCol : Function.Injective col)
    {m : ℕ} (hM : Fintype.card U + m = n)
    {δ w : ℝ} (hδ : 0 ≤ δ)
    (hSmall : (2 + 4 * (D : ℝ)) * (2 * δ) ≤ 1 / 4)
    (hPoint : 4 * (2 + 16 * (D : ℝ) ^ 2) * (δ + ((m : ℝ) / Fintype.card U) * (r + 1)) ≤ 1 / 4)
    (hScale : 8 * (2 + 16 * (D : ℝ) ^ 2) * (r + 1) ≤ w ^ 2) :
    let μ := (palettePathTypeLaw slot).weight
    let rows := (univ : Finset U).image row
    let cols := (univ : Finset U).image col
    let u (s : U) := ∑ i, if row s + shift i ∈ cols then 0 else μ i
    let v (s : U) := ∑ i, if col s - shift i ∈ rows then 0 else μ i
    let L := (2 + 4 * D * (r - 1)) + (2 + 4 * D * (r - 1))
    (∀ j : Fin D, ∀ x, ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n),
      (if y ∈ rows then shiftAverage shift μ (deletedSiteIndicator cols) y else 0) ≤ δ) →
    (∀ j : Fin D, ∀ x, ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n),
      shiftAverage (fun i => -shift i) μ (deletedSiteIndicator rows) y ≤ δ) →
    ∃ (Sample : Sum U U → Type (max u v)) (finite : ∀ z, Fintype (Sample z)),
      let _ := finite
      ∃ P : MarginPathFamily shift row col Sample,
        (∀ z p, (P.path z p).length ≤ L) ∧
        (∀ z p e, e ∈ P.path z p → isLiveEdge rows cols e) ∧
        (∀ x, P.rowMass x = (∑ s, if row s = x then 1 else 0) / (Fintype.card U : ℝ)) ∧
        (∀ i x, (∑ s, P.meanLoad (.inl s) i x) + (∑ s, P.meanLoad (.inr s) i x) ≤ w ^ 2 * μ i) ∧
        (∀ i x, P.weightedLoad u v i x ≤ μ i / 4) ∧
        ∀ i, (∑ x, P.weightedLoad u v i x) ≤ (m : ℝ) * w ^ 2 * μ i := by
  classical
  intro μ rows cols u v L hRows hCols
  let initial := palettePathTypeLaw slot
  let groups := FiniteLaw.product (fun _ : Fin D => FiniteLaw.uniform (Fin M))
  let pick := paletteDigitGroups shift r slot hStep
  let K : ℝ := 2 + 16 * (D : ℝ) ^ 2
  let B (i : I) := K * (r + 1) * μ i
  let C (i : I) := K * δ * μ i
  let fullRow := shiftAverage shift μ (deletedSiteIndicator cols)
  let fullCol := shiftAverage (fun i => -shift i) μ (deletedSiteIndicator rows)
  have hU (s : U) : u s = fullRow (row s) := by
    simp only [u, fullRow, shiftAverage, deletedSiteIndicator, mul_ite, mul_zero, mul_one]
  have hV (s : U) : v s = fullCol (col s) := by
    simp only [v, fullCol, shiftAverage, deletedSiteIndicator, mul_ite, mul_zero, mul_one, sub_eq_add_neg]
  have hDeleted (place : U → ZMod n) (hPlace : Function.Injective place) :
      (univ \ (univ : Finset U).image place).card = m := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card, card_image_of_injective _ hPlace, card_univ]
    omega
  have hu : (∑ s, u s) ≤ (m : ℝ) := by
    simp_rw [hU]
    rw [← hDeleted col hCol]
    exact supported_palette_deficit_mass_le shift μ initial.nonnegative initial.total row hRow cols
  have hv : (∑ s, v s) ≤ (m : ℝ) := by
    simp_rw [hV]
    rw [← hDeleted row hRow]
    exact supported_palette_deficit_mass_le (fun i => -shift i) μ initial.nonnegative initial.total col hCol rows
  have hu₀ (s : U) : 0 ≤ u s := by rw [hU]; exact palette_deficit_nonneg shift μ initial.nonnegative cols _
  have hv₀ (s : U) : 0 ≤ v s := by rw [hV]; exact palette_deficit_nonneg _ μ initial.nonnegative rows _
  have hHcol (j : Fin D) (x : ZMod n) :
      (∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n), if y ∈ cols then fullCol y else 0) ≤ δ := by
    refine (sum_le_sum (g := fun y => fullCol y) (fun y _ => ?_)).trans (hCols j x)
    split_ifs
    · exact le_rfl
    · exact palette_deficit_nonneg _ μ initial.nonnegative rows _
  have hUnit (forward : Bool) (place : U → ZMod n) (hPlace : Function.Injective place) (i : I) (x : ZMod n) :=
    paletteRaw_live_source_load_le shift hr slot hStep forward place hPlace (fun _ => 1)
      (fun _ => zero_le_one) (by positivity : 0 ≤ (r : ℝ) + 1)
      (fun j y => paletteRaw_unit_segment r place ((r ^ j.val : ℕ) : ZMod n) y) i x
  have hd : 0 < D := by simpa only [Fintype.card_fin] using Fintype.card_pos (α := Fin D)
  obtain ⟨Sample, finite, P, hLen, hLive, hMass, hUnit', hWeighted, hTotal⟩ :=
    exists_palette_margin_paths shift hr hd hBase initial groups pick rows cols row col
      (fun s => mem_image_of_mem _ (mem_univ s)) (fun s => mem_image_of_mem _ (mem_univ s))
      hδ hSmall hRows hCols u v hu₀ hv₀ hu hv B C B (fun i => by
        have h := initial.nonnegative i
        dsimp only [B, K, μ]
        positivity)
      (fun i x => by simpa only [one_mul] using hUnit true row hRow i x)
      (fun i x => by simpa only [one_mul] using hUnit false col hCol i x)
      (fun i x => by
        simpa only [hU] using paletteRaw_live_source_load_le shift hr slot hStep
          true row hRow fullRow (palette_deficit_nonneg shift μ initial.nonnegative cols) hδ hRows i x)
      (fun i x => by
        simpa only [hV] using paletteRaw_live_source_load_le shift hr slot hStep
          false col hCol fullCol (palette_deficit_nonneg _ μ initial.nonnegative rows) hδ hHcol i x)
      (fun s i => paletteRaw_group_total_load_le shift hr slot hStep true (row s) i)
      (fun s i => paletteRaw_group_total_load_le shift hr slot hStep false (col s) i)
  refine ⟨Sample, finite, P, hLen, hLive, hMass, ?_, ?_, ?_⟩
  · intro i x
    refine (hUnit' i x).trans ?_
    calc
      8 * B i = (8 * K * (r + 1)) * μ i := by dsimp only [B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hScale (initial.nonnegative i)
  · intro i x
    refine (hWeighted i x).trans ?_
    calc
      _ = (4 * K * (δ + ((m : ℝ) / Fintype.card U) * (r + 1))) * μ i := by dsimp only [C, B]; ring
      _ ≤ (1 / 4 : ℝ) * μ i := mul_le_mul_of_nonneg_right hPoint (initial.nonnegative i)
      _ = _ := by ring
  · intro i
    refine (hTotal i).trans ?_
    calc
      _ = (8 * K * (r + 1)) * ((m : ℝ) * μ i) := by dsimp only [B]; ring
      _ ≤ w ^ 2 * ((m : ℝ) * μ i) :=
        mul_le_mul_of_nonneg_right hScale (mul_nonneg (Nat.cast_nonneg m) (initial.nonnegative i))
      _ = _ := by ring

end HarmoniousTrees.Compact
