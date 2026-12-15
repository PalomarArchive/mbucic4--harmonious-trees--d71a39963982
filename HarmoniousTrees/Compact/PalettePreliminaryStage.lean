module

public import HarmoniousTrees.Compact.PaletteActiveStage
public import HarmoniousTrees.Compact.PaletteLeafJoint
public import HarmoniousTrees.Compact.PaletteTailScales
public import HarmoniousTrees.Compact.PaletteFinishPreliminary
public import HarmoniousTrees.Compact.PaletteBuildCatalogue

@[expose] public section

/-! Assemble the core, inactive leaves, reserve catalogue and exact matching on one tree. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact ActiveMass

variable {n D j r : ℕ} [NeZero n]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
theorem rainbow_of_palette_parameters (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    [Fintype (skeletonVertices T)] (hT : T.IsTree) (hn : 4160 ≤ n) {w : ℝ}
    (hw : 324 ≤ w) (hLog : 1 ≤ Real.log w) (hRatio : Real.log (n : ℝ) / Real.log w = D)
    (hSparse : ((nonleaves T).card : ℝ) ≤ n / w ^ 100)
    (hD : 0 < D) (hj : 64 * D ≤ j + 1) (hBig : 4 * (1152 * D + 16) ≤ j + 1)
    (hFlat : (n : ℝ) / w ≤ ((j + 1 : ℕ) : ℝ) * SortedQuotas.raw T j)
    (hFail : D + 1 + D < n ^ 2) (hr : 2 ≤ r) (hR : (r : ℝ) ≤ 2 * w) (hBase : n < r ^ D)
    (hRej : 8 * (D * (r * (2 * r + 1) * r)) ≤ n)
    (hLarge : 8 * (8 * (D : ℝ) + 12) ≤ w)
    (hCost : ∀ H ≤ n, paletteCatalogueFactor D * (r : ℝ) * ((Nat.log 2 H : ℝ) + 2) ≤ w ^ 2 / 64)
    (budget : PalettePathBudget n D r w (paletteIncidenceConstant D *
      (1 / ((j + 1 : ℕ) : ℝ) + 1 / w ^ 16))) :
    ∃ final : Fin n → ZMod n, IsRainbowBijection T final := by
  classical
  have hn₃ : 3 ≤ n := by omega
  have hw₀ : 0 < w := by linarith only [hw]
  have hw₁ : 1 ≤ w := by linarith only [hw]
  have hw₂ : 2 ≤ w := by linarith only [hw]
  have hFail' : 2 * D < n ^ 2 := by omega
  let m := (j + 1) / (32 * D)
  have hm : 0 < m := Nat.div_pos (by omega) (by omega)
  letI : Nonempty (Fin D) := ⟨⟨0,hD⟩⟩
  letI : Nonempty (Fin ((j + 1) / (32 * D))) := ⟨⟨0,hm⟩⟩
  let B := paletteProbeCap D
  let M := 16 / ((j + 1 : ℕ) : ℝ)
  let S := palettePrelabelSites T w
  obtain ⟨l,slot,f,hCount,hRain,hMissing,hShift,hWeight,hLower,hStep,hSafe,hOcc,hSeg⟩ :=
    exists_palette_active_stage T hT hn hw hLog hRatio hSparse hD hj hBig hFlat hFail hR hRej
  let shift (i : paletteParents T w) := f i.val
  letI : Nonempty (paletteParents T w : Type) := ⟨slot (Classical.arbitrary _)⟩
  let law := palettePathTypeLaw slot
  have hSpace : 4 * S.card + 2 ≤ n := (palette_labelling_space T hT.connected hn hw₂ hSparse).2
  have hM : 0 < M := by unfold M; positivity
  have hB : 0 < (B : ℝ) + 1 := by positivity
  obtain ⟨g,hAgree,hG,hAvoid,hDone⟩ := exists_palette_inactive_labelling T hT hn₃ f shift hShift
    law.weight law.nonnegative law.total hM hB hWeight hOcc hw₀ hLog hFail' hSpace hRain hMissing hSeg
  have hOld (i : paletteParents T w) : i.val ∈ nonleaves T :=
    paletteParents_subset_nonleaves T hT.connected hn₃ hw₀ i.property
  have hSites : S.Nonempty := by
    let i : paletteParents T w := Classical.arbitrary _
    exact ⟨i.val,palette_nonleaves_prelabel T w (hOld i)⟩
  obtain ⟨type,hLeaf,hMem,hQuota⟩ := exists_palette_physical_types T hT.connected hn₃ hw₀
  let parent (v : {v : Fin n // v ∉ S}) : S := ⟨(type v).val,hMem v⟩
  let q (i : paletteParents T w) := Nat.card {v // type v = i}
  have hQ (i : paletteParents T w) : w ^ 64 ≤ (q i : ℝ) := by
    rw [show q i = _ from hQuota i]
    exact (mem_filter.mp i.property).2
  have hPath (i) : (n : ℝ) * law.weight i / (16 * w) ≤ q i := by
    rw [show q i = _ from hQuota i]
    exact hLower i
  have hSum : ∑ i, q i ≤ n := by
    unfold q
    simp_rw [Nat.card_eq_fintype_card]
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv type)]
    exact (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq (Fintype.card_fin n)
  obtain ⟨R⟩ := exists_palette_reserve_list shift slot hr hBase hStep hSafe hw₂ q hQ hSum hPath hCost
  have hb : (S.card : ℝ) ≤ 2 * (n : ℝ) / w ^ 36 :=
    palettePrelabelSites_card_le T hT.connected hn₃ hw₁ hSparse
  have hSmall : (l : ℝ) ≤ (n : ℝ) / w ^ 100 := (Nat.cast_le.mpr hCount).trans hSparse
  have hBound := palette_all_incidence_costs (p := j+1) (by omega : 0 < n) hw₁ hRatio hR hSmall hb
  exact rainbow_of_palette_preliminary T hT (Fintype.card_fin n) S hSites g hG hAvoid parent hLeaf shift
    type (fun v => hAgree _ (hOld (type v))) hShift slot (by omega) hBase.le hStep budget R
    (by linarith only [hw]) hLog hFail' hb hR hLarge hM hB hBound hQ hPath hWeight hOcc hDone.row hDone.column

end HarmoniousTrees.Compact
