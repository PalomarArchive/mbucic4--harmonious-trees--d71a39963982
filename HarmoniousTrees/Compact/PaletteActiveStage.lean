module

public import HarmoniousTrees.Compact.PaletteTreeJointLabel
public import HarmoniousTrees.Compact.PaletteMissingExtension
public import HarmoniousTrees.Compact.PaletteGroupSizes
public import HarmoniousTrees.Compact.PaletteProbeScales

@[expose] public section

/-! All nonleaves have labels. The selected groups are embedded into the actual active parents. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact ActiveMass

variable {n D j r : ℕ} [NeZero n] [Nonempty (Fin D)] [Nonempty (Fin ((j + 1) / (32 * D)))]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem exists_palette_active_stage (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    [Fintype (skeletonVertices T)] (hT : T.IsTree) (hn : 4160 ≤ n) {w : ℝ}
    (hw : 324 ≤ w) (hLog : 1 ≤ Real.log w) (hRatio : Real.log (n : ℝ) / Real.log w = D)
    (hSparse : ((nonleaves T).card : ℝ) ≤ n / w ^ 100)
    (hD : 0 < D) (hj : 64 * D ≤ j + 1) (hBig : 4 * (1152 * D + 16) ≤ j + 1)
    (hFlat : (n : ℝ) / w ≤ ((j + 1 : ℕ) : ℝ) * SortedQuotas.raw T j)
    (hFail : D + 1 + D < n ^ 2) (hR : (r : ℝ) ≤ 2 * w)
    (hRej : 8 * (D * (r * (2 * r + 1) * r)) ≤ n) :
    let B := paletteProbeCap D
    let M := 16 / ((j + 1 : ℕ) : ℝ)
    let P := nonleaves T
    ∃ (l : ℕ) (slot : Fin D × Fin ((j + 1) / (32 * D)) × Fin 4 ↪ paletteParents T w)
      (f : Fin n → ZMod n),
      let shift (i : paletteParents T w) := f i.val
      let μ := (palettePathTypeLaw slot).weight
      l ≤ P.card ∧ RainbowOn T P f ∧ reservedColour T P 1 f ∉ batchOldColours T P f ∧
      Function.Injective shift ∧ (∀ i, μ i ≤ M) ∧
      (∀ i, (n : ℝ) * μ i / (16*w) ≤ (leafNeighbourCount T i.val : ℝ)) ∧
      (∀ a b, (shift (slot (a,b,1)) - shift (slot (a,b,0))) +
        (shift (slot (a,b,3)) - shift (slot (a,b,2))) = ((r ^ a.val : ℕ) : ZMod n)) ∧
      (∀ a b, PaletteSafeIncrement n D r (shift (slot (a,b,1)) - shift (slot (a,b,0))) ∧
        PaletteSafeIncrement n D r (shift (slot (a,b,3)) - shift (slot (a,b,2)))) ∧
      (∀ a : Fin D, ∀ h x, (((univ : Finset (paletteParents T w)).image shift ∩
        paletteDifferenceProbe r ((r ^ a.val : ℕ) : ZMod n) h x).card : ℝ) ≤ (B : ℝ) + 1) ∧
      PaletteSegmentEstimates shift μ (P.image f) (insert (reservedColour T P 1 f) (batchOldColours T P f))
        D r (paletteCoreSegmentBound n l r B w M + 3 * (M * ((B : ℝ) + 1))) := by
  classical
  intro B M P
  have hw₀ : 0 < w := by linarith only [hw]
  have hw₁ : 1 ≤ w := by linarith only [hw]
  have hn₃ : 3 ≤ n := by omega
  let m := (j + 1) / (32 * D)
  have hSize := (palette_group_count (j+1) D hD hj).2
  have hI := hBig.trans (palette_core_large_of_quota T hT.connected hn₃ hw₁ hSparse hFlat)
  let step (a : Fin D) := ((r ^ a.val : ℕ) : ZMod n)
  obtain ⟨bad,hBad,hSafe⟩ := exists_bad_palette_increments r step
  let u := FiniteLaw.uniform (Fin D × Fin m × Fin 4)
  have hM : 0 < M := by unfold M; positivity
  have hB : 1 ≤ B := paletteProbeCap_pos D
  have hCore := (palette_labelling_space T hT.connected hn (by linarith : 2 ≤ w) hSparse).1
  have hSmall := palette_core_small_of_sparse (by omega : 0 < n) hw hRatio hSparse hR
  obtain ⟨v,group,label,hEst,hDeg,hExt,hGroups,hCond⟩ :=
    exists_palette_tree_joint_label T hT hn₃ hw₁ hLog hSparse hD hj hFlat hCore bad
      ((Nat.mul_le_mul_left 8 hBad).trans hRej) u.weight u.nonnegative u.total r B step (paletteMissingSlope T)
      hM (palette_uniform_group_weight (Nat.succ_pos _) hSize) hFail hB hSmall
  let old := P.erase v.val
  have hv : v.val ∈ P := by
    exact Eq.mp (congrArg (fun s : Set (Fin n) => v.val ∈ s)
      (skeleton_eq_nonleaves T hT.connected (by omega : 2 ≤ n))) v.property
  have hi : insert v.val old = P := insert_erase hv
  have hOld : old.card ≤ P.card := card_le_card (erase_subset _ _)
  have hAf (c) := hEst.occupancy (.inr c)
  obtain ⟨z,hRain,hAvoid⟩ := palette_choose_missing T hT.isAcyclic hT.connected (by omega) v hDeg hExt
    (by linarith : 64 ≤ w) hRatio hI hSparse label hEst.rainbow
    (fun c => (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (hAf c))
  let f := Function.update label v.val z
  let parent := Function.Embedding.subtype fun i : Fin n => i ∈ paletteParents T w
  let slot : Fin D × Fin m × Fin 4 ↪ paletteParents T w :=
    ⟨fun t => ⟨group t,mem_filter.mpr ⟨mem_univ _,(hGroups t).2.1⟩⟩,
      fun _ _ he => group.injective (congrArg Subtype.val he)⟩
  letI : Nonempty (paletteParents T w : Type) := ⟨slot (Classical.arbitrary _)⟩
  have hParent (i) : parent i ∈ insert v.val old := by
    rw [hi]
    exact paletteParents_subset_nonleaves T hT.connected hn₃ hw₀ i.property
  have hWeight := (palette_group_weight slot (Nat.succ_pos _) hSize).2
  have hSmall' : paletteCoreProbeBound n old.card ((r+1)^2) w ≤ B := by
    apply le_trans _ hSmall
    unfold paletteCoreProbeBound
    gcongr
  have hLast := palette_extend_missing T old label v.val (notMem_erase _ _) z
    (palette_missing_neighbors T hT.connected (by omega) v hDeg) parent hParent slot
    (fun t => (hGroups t).1) (paletteMissingSlope T v.val) hw₀ hM hWeight hSmall' hEst
    (by rw [hi]; exact hRain)
  dsimp only at hLast
  rw [hi] at hLast
  have hCond' (a : Fin D) (b : Fin m) :
      PaletteQuartetCondition (fun s => f (slot (a,b,s)).val) (step a) bad := by
    have hEq (t : Fin D × Fin m × Fin 4) : f (slot t).val = label (group t) :=
      Function.update_of_ne (mem_erase.mp (hGroups t).1).1 _ _
    simp only [hEq]
    exact hCond a b
  refine ⟨old.card,slot,f,hOld,hRain,hAvoid,hLast.1,hWeight,?_,fun a b => (hCond' a b).1,
    fun a b => ⟨hSafe _ (hCond' a b).2.1,hSafe _ (hCond' a b).2.2⟩,hLast.2.1,hLast.2.2⟩
  exact palettePathTypeLaw_quota_lower slot (fun i => leafNeighbourCount T i.val)
    (p := ((j+1 : ℕ) : ℝ)) hw₀ (by exact_mod_cast hSize) (fun a b s => (hGroups (a,b,s)).2.2)

end HarmoniousTrees.Compact
