module

public import HarmoniousTrees.Compact.PaletteSegmentExtension
public import HarmoniousTrees.Compact.PalettePhysicalLeaves
public import HarmoniousTrees.Compact.PaletteExposure

@[expose] public section

/-! Extend to every inactive leaf, preserving the missing colour and the two deletion bounds. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact ActiveMass

variable {n D r : ℕ} [NeZero n] {I : Type*} [Fintype I] [Nonempty I]

set_option maxHeartbeats 700000 in
theorem exists_palette_inactive_labelling (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 3 ≤ n) (label : Fin n → ZMod n)
    (shift : I → ZMod n) (hShift : Function.Injective shift)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hTotal : ∑ i, μ i = 1)
    {M B w ε : ℝ} (hM : 0 < M) (hB : 0 < B) (hWeight : ∀ i, μ i ≤ M)
    (hOcc : ∀ j : Fin D, ∀ h x, (((univ : Finset I).image shift ∩
      paletteDifferenceProbe r ((r ^ j.val : ℕ) : ZMod n) h x).card : ℝ) ≤ B)
    (hw : 0 < w) (hLog : 1 ≤ Real.log w) (hFail : 2 * D < n ^ 2)
    (hSpace : 4 * (palettePrelabelSites T w).card + 2 ≤ n) :
    let P := nonleaves T
    let c := reservedColour T P 1 label
    let S := palettePrelabelSites T w
    RainbowOn T P label → c ∉ batchOldColours T P label →
    PaletteSegmentEstimates shift μ (P.image label) (insert c (batchOldColours T P label)) D r ε →
    ∃ f : Fin n → ZMod n, (∀ v ∈ P, f v = label v) ∧ RainbowOn T S f ∧
      reservedColour T S 1 f ∉ batchOldColours T S f ∧
      PaletteSegmentEstimates shift μ (S.image f)
        (insert (reservedColour T S 1 f) (batchOldColours T S f)) D r
        (ε + paletteLeafBound n r S.card w B M) := by
  classical
  intro P c S hRain hc hSeg
  obtain ⟨leaves,root,hNodup,hNew,hLeaf,hUnion,hLen⟩ := exists_palette_inactive_list T hT.connected hn w
  change P ∪ leaves.toFinset = S at hUnion
  have hBudget (j : ℕ) (_ : j < leaves.length) (f : Fin n → ZMod n) :
      let old := P ∪ (leaves.take j).toFinset
      2 * ((old.image f).card + (insert c (batchOldColours T old f)).card) ≤ Fintype.card (ZMod n) := by
    intro old
    have hSub : old ⊆ S := by
      rw [← hUnion]
      apply union_subset_union (Subset.refl _)
      intro v hv
      exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hv))
    have ha : (old.image f).card ≤ S.card := card_image_le.trans (card_le_card hSub)
    have hb := (card_batchOldColours_le T hT.isAcyclic old f).trans (card_le_card hSub)
    have hd := card_insert_le c (batchOldColours T old f)
    rw [ZMod.card]
    change 4 * S.card + 2 ≤ n at hSpace
    omega
  obtain ⟨next,hDom,hLegal⟩ := exists_palette_leaf_schedule_law T P label hRain c hc
    leaves hNodup hNew root hLeaf hBudget
  let offset := paletteLeafOffset label leaves root
  obtain ⟨hist,hHist,hCost⟩ := exists_palette_leaf_history shift hShift μ hμ hTotal hM hB hWeight
    hOcc hw hLog hFail offset leaves.length next hDom
  let f := paletteLeafScheduleLabel label leaves leaves.length hist
  let extra := reserveSites (fun _ => ∅) (fun t s => {offset t s}) leaves.length hist
  have hL := hLegal leaves.length le_rfl hist hHist
  have hSites := palette_leaf_sites T P label leaves hNodup hNew root hLeaf leaves.length le_rfl hist
  simp only [List.take_length, hUnion] at hL hSites
  obtain ⟨hAgree,hC,hRows,hCols⟩ := hSites
  refine ⟨f,hAgree,hL.1,?_,?_⟩
  · change reservedColour T S 1 f = c at hC
    rw [hC]
    exact hL.2
  · change reservedColour T S 1 f = c at hC
    change S.image f = P.image label ∪ extra false at hRows
    change batchOldColours T S f = batchOldColours T P label ∪ extra true at hCols
    rw [hRows,hC,hCols,← insert_union]
    refine hSeg.extend hμ extra (fun side j x => (hCost side j x).trans ?_)
    unfold paletteLeafBound
    gcongr

end HarmoniousTrees.Compact
