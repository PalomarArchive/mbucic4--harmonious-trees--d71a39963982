module

public import HarmoniousTrees.Compact.PaletteSegmentExtension
public import HarmoniousTrees.Compact.PaletteChooseMissing
public import HarmoniousTrees.Compact.PaletteCoreTail

@[expose] public section

/-! The last core vertex adds at most three deleted colours and one deleted label. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact ActiveMass

variable {n D m r B : ℕ} [NeZero n] [Nonempty (Fin D)] [Nonempty (Fin m)]
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {w M : ℝ}

theorem palette_insert_probe_le (old : Finset (Fin n)) (label : Fin n → ZMod n)
    (v : Fin n) (hv : v ∉ old) (z : ZMod n) (parent : I → Fin n)
    (hParent : ∀ i, parent i ∈ insert v old) (P : Finset (ZMod n))
    (hP : ((old.image label ∩ P).card : ℝ) ≤ B) :
    ((univ.image (Function.update label v z ∘ parent) ∩ P).card : ℝ) ≤ (B : ℝ) + 1 := by
  classical
  have hSub : univ.image (Function.update label v z ∘ parent) ∩ P ⊆ insert z (old.image label ∩ P) := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_inter.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    rcases mem_insert.mp (hParent i) with he | he
    · exact mem_insert.mpr (Or.inl (by simp [he]))
    · have hne : parent i ≠ v := fun h => hv (h ▸ he)
      exact mem_insert_of_mem (mem_inter.mpr ⟨mem_image.mpr ⟨parent i,he,by simp [hne]⟩,hb⟩)
  have hSize := (card_le_card hSub).trans (card_insert_le _ _)
  exact (Nat.cast_le.mpr hSize).trans (by push_cast; exact add_le_add hP le_rfl)

set_option maxHeartbeats 900000 in
theorem palette_extend_missing (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (old : Finset (Fin n)) (label : Fin n → ZMod n) (v : Fin n) (hv : v ∉ old) (z : ZMod n)
    (hNeigh : (old.filter (T.Adj v)).card ≤ 2)
    (parent : I ↪ Fin n) (hParent : ∀ i, parent i ∈ insert v old)
    (slot : Fin D × Fin m × Fin 4 ↪ I) (hOld : ∀ t, parent (slot t) ∈ old)
    (slope : ZMod n) (hw : 0 < w) (hM : 0 < M) (hWeight : ∀ i, (palettePathTypeLaw slot).weight i ≤ M)
    (hSmall : paletteCoreProbeBound n old.card ((r + 1) ^ 2) w ≤ B)
    (hEst : PaletteCoreEstimates T old label (parent ∘ slot)
      (FiniteLaw.uniform (Fin D × Fin m × Fin 4)).weight r B
      (fun j : Fin D => ((r ^ j.val : ℕ) : ZMod n)) slope w M)
    (hRain : RainbowOn T (insert v old) (Function.update label v z)) :
    let f := Function.update label v z
    let sites := insert v old
    let shift := f ∘ parent
    let used := insert (reservedColour T sites 1 f) (batchOldColours T sites f)
    Function.Injective shift ∧
    (∀ j : Fin D, ∀ h x, (((univ : Finset I).image shift ∩
      paletteDifferenceProbe r ((r ^ j.val : ℕ) : ZMod n) h x).card : ℝ) ≤ (B : ℝ) + 1) ∧
    PaletteSegmentEstimates shift (palettePathTypeLaw slot).weight (sites.image f) used D r
      (paletteCoreSegmentBound n old.card r B w M + 3 * (M * ((B : ℝ) + 1))) := by
  classical
  intro f sites shift used
  let μ := (palettePathTypeLaw slot).weight
  have hμ : ∀ i, 0 ≤ μ i := (palettePathTypeLaw slot).nonnegative
  have hAt (x) (hx : x ∈ old) : f x = label x :=
    Function.update_of_ne (show x ≠ v from fun he => hv (he ▸ hx)) _ _
  have hShift : Function.Injective shift := fun i j he =>
    parent.injective (hRain.1 (hParent i) (hParent j) he)
  have hOcc (j : Fin D) (h x : ZMod n) : (((univ : Finset I).image shift ∩
      paletteDifferenceProbe r ((r ^ j.val : ℕ) : ZMod n) h x).card : ℝ) ≤ (B : ℝ) + 1 := by
    apply palette_insert_probe_le old label v hv z parent hParent _ (B := B)
    have hp := hEst.occupancy (.inl (j,h,x))
    exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
      (hp.trans (palette_core_probe_small hw.le hSmall (paletteDifferenceProbe_card_le _ _ _ _)))
  refine ⟨hShift,hOcc,?_⟩
  have hCore : PaletteSegmentEstimates shift μ (old.image label) (batchOldColours T old label) D r
      (paletteCoreSegmentBound n old.card r B w M) := by
    apply PaletteSegmentEstimates.map_group slot
    have hEq : shift ∘ slot = label ∘ (parent ∘ slot) := funext fun t => hAt _ (hOld t)
    rw [hEq]
    exact ⟨fun j x => hEst.row j x _ (Subset.refl _), hEst.column⟩
  let newCols := (old.filter (T.Adj v)).image (fun x => z + label x)
  let c := reservedColour T sites 1 f
  let extra (side : Bool) : Finset (ZMod n) := if side then insert c newCols else {z}
  have hCount (side : Bool) : (extra side).card ≤ 3 := by
    cases side
    · simp [extra]
    · have hc : newCols.card ≤ 2 := card_image_le.trans hNeigh
      exact (card_insert_le c newCols).trans (by omega)
  have hRows : sites.image f = old.image label ∪ extra false := by
    have hOld' : old.image f = old.image label := image_congr hAt
    change (insert v old).image f = old.image label ∪ {z}
    rw [image_insert,hOld',show f v = z from Function.update_self ..,union_comm,singleton_union]
  have hCols : used = batchOldColours T old label ∪ extra true := by
    change insert c (batchOldColours T (insert v old) (Function.update label v z)) =
      batchOldColours T old label ∪ insert c newCols
    rw [batchOldColours_insert T old label hv z]
    exact (union_insert _ _ _).symm
  rw [hRows,hCols]
  refine hCore.extend hμ extra (fun side j x => ?_)
  exact (palette_set_visit_le hShift hμ hM.le hWeight hOcc side j x (extra side)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hCount side) (by positivity))

end HarmoniousTrees.Compact
