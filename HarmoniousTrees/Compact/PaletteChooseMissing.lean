module

public import HarmoniousTrees.Compact.PaletteCoreProbeBound
public import HarmoniousTrees.Compact.PaletteTreeLabel
public import HarmoniousTrees.Compact.PaletteMissingBudget
public import HarmoniousTrees.Compact.PaletteMissingStep

@[expose] public section

/-! The attainable affine class of the last vertex is known when the core probes are chosen. -/

namespace HarmoniousTrees.Compact

open Finset ActiveMass

variable {n D : ℕ} [NeZero n]

noncomputable def paletteMissingSlope (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (v : Fin n) : ZMod n := -((T.degree v - 1 : ℕ) : ZMod n)

theorem palette_missing_neighbors (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    [Fintype (skeletonVertices T)] (hT : T.Connected) (hn : 2 ≤ n)
    (v : skeletonVertices T) (hDegree : (T.induce (skeletonVertices T)).degree v ≤ 2) :
    (((nonleaves T).erase v.val).filter (T.Adj v.val)).card ≤ 2 := by
  classical
  let U := T.induce (skeletonVertices T)
  have hS := skeleton_eq_nonleaves T hT hn
  have hSub : ((nonleaves T).erase v.val).filter (T.Adj v.val) ⊆
      (U.neighborFinset v).image Subtype.val := by
    intro x hx
    obtain ⟨hMem,ha⟩ := mem_filter.mp hx
    have he : x ∈ skeletonVertices T := by
      rw [hS]
      exact (mem_erase.mp hMem).2
    exact mem_image.mpr ⟨⟨x, he⟩, (U.mem_neighborFinset v _).mpr ha, rfl⟩
  refine (card_le_card hSub).trans (card_image_le.trans ?_)
  rw [SimpleGraph.card_neighborFinset_eq_degree]
  exact hDegree

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem palette_choose_missing (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hTree : T.IsAcyclic)
    [Fintype (skeletonVertices T)] (hT : T.Connected) (hn : 2 ≤ n)
    (v : skeletonVertices T) (hDegree : (T.induce (skeletonVertices T)).degree v ≤ 2)
    (hExt : T.degree v.val * (nonleaves T).card ≤ 8 * n)
    {w : ℝ} (hw : 64 ≤ w) (hLog : Real.log (n : ℝ) / Real.log w = D)
    (hI : 4 * (1152 * D + 16) ≤ (nonleaves T).card)
    (hSparse : ((nonleaves T).card : ℝ) ≤ (n : ℝ) / w ^ 100) (label : Fin n → ZMod n) :
    let old := (nonleaves T).erase v.val
    let a := paletteMissingSlope T v.val
    RainbowOn T old label →
    (∀ c, ((batchOldColours T old label ∩ affineValues a c).card : ℝ) ≤
      paletteCoreProbeBound n old.card (affineValues a c).card w) →
    ∃ z : ZMod n, let f := Function.update label v.val z
      RainbowOn T (nonleaves T) f ∧ reservedColour T (nonleaves T) 1 f ∉ batchOldColours T (nonleaves T) f := by
  classical
  intro old a hRainbow hAff
  have hv : v.val ∈ nonleaves T := by
    exact Eq.mp (congrArg (fun s : Set (Fin n) => v.val ∈ s) (skeleton_eq_nonleaves T hT hn)) v.property
  have hdeg := (mem_nonleaves_iff_degree_ge_two T hT hn v.val).mp hv
  have hv' : v.val ∉ old := notMem_erase _ _
  have he : insert v.val old = nonleaves T := insert_erase hv
  have hSize : old.card ≤ (nonleaves T).card := card_le_card (erase_subset _ _)
  let s := addOrderOf a
  have hSlope : (nonleaves T).card ≤ 8 * s :=
    missing_colour_order_lower (n := n) (w := T.degree v.val - 1) (by omega)
      ((Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans hExt)
  have hAff' (c) : ((batchOldColours T old label ∩ affineValues a c).card : ℝ) ≤
      36 * w * (nonleaves T).card * s / n + 144 * D := by
    apply (hAff c).trans
    unfold paletteCoreProbeBound
    have hCount : (affineValues a c).card ≤ s := card_affineValues_le _ _
    have hw' : 0 ≤ w := by linarith only [hw]
    rw [show 4 * Real.log (n : ℝ) * 36 / Real.log w = 144 * D by rw [← hLog]; ring,
      show 36 * w * ((nonleaves T).card : ℝ) * s / n =
        w * (36 * (nonleaves T).card * s / n) by ring]
    gcongr
  have hCard : (batchOldColours T old label).card ≤ (nonleaves T).card :=
    (card_batchOldColours_le T hTree old label).trans hSize
  have hChoice := exists_palette_last_nonleaf T old label hRainbow hv' (by omega)
  rw [he] at hChoice
  apply hChoice
  refine palette_missing_budget_of_bounds (by omega : 0 < n) hw hI hSparse
    (card_image_le.trans hSize) hCard
    (card_image_le.trans (palette_missing_neighbors T hT hn v hDegree)) ?_ hSlope (hAff' _)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ T.degree v.val)]
  exact hExt

end HarmoniousTrees.Compact
