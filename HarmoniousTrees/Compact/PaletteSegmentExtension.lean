module

public import HarmoniousTrees.Compact.PaletteLeafTail
public import HarmoniousTrees.Compact.PaletteGroupModel

@[expose] public section

/-! Accumulate the costs of the missing vertex and inactive leaves in both directions. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact TradePlacement

variable {I : Type*} [Fintype I] {n D r : ℕ} [NeZero n]

structure PaletteSegmentEstimates (shift : I → ZMod n) (μ : I → ℝ) (rows cols : Finset (ZMod n))
    (D r : ℕ) (ε : ℝ) : Prop where
  row : ∀ j : Fin D, ∀ x, (∑ y ∈ paletteSegmentAt n r j x, if y ∈ rows then 0 else
      shiftAverage shift μ (fun z => if z ∈ cols then 1 else 0) y) ≤ ε
  column : ∀ j : Fin D, ∀ x, (∑ y ∈ paletteSegmentAt n r j x,
      shiftAverage (fun i => -shift i) μ (fun z => if z ∈ rows then 1 else 0) y) ≤ ε

variable {μ : I → ℝ} {shift : I → ZMod n} {rows cols : Finset (ZMod n)} {ε : ℝ}

theorem PaletteSegmentEstimates.extend (h : PaletteSegmentEstimates shift μ rows cols D r ε)
    (hμ : ∀ i, 0 ≤ μ i) (extra : Bool → Finset (ZMod n)) {cost : ℝ}
    (hCost : ∀ side (j : Fin D) x,
      weightedSiteProbe μ (translatedSegmentProbe (paletteSegmentAt n r j x) (paletteProbeShift shift side))
        (extra side) ≤ cost) :
    PaletteSegmentEstimates shift μ (rows ∪ extra false) (cols ∪ extra true) D r (ε + cost) := by
  have hDel (s : Finset (ZMod n)) : deletedSiteIndicator (univ \ s) =
      (fun y => if y ∈ s then 1 else 0) := by
    funext y
    by_cases hy : y ∈ s <;> simp [deletedSiteIndicator,hy]
  constructor
  · intro j x
    have hu := palette_row_union_le shift μ hμ (paletteSegmentAt n r j x) rows cols (extra false) (extra true)
    rw [hDel] at hu
    simp only [mem_sdiff,mem_univ,true_and,ite_not] at hu
    exact hu.trans (add_le_add (h.row j x) (hCost true j x))
  · intro j x
    have hu := palette_column_union_le shift μ hμ (paletteSegmentAt n r j x) rows (extra false)
    rw [hDel] at hu
    exact hu.trans (add_le_add (h.column j x) (hCost false j x))

theorem palette_set_visit_le [Nonempty I] (hShift : Function.Injective shift)
    (hμ : ∀ i, 0 ≤ μ i) {M B : ℝ} (hM : 0 ≤ M) (hWeight : ∀ i, μ i ≤ M)
    (hOcc : ∀ j : Fin D, ∀ h x, (((univ : Finset I).image shift ∩
      paletteDifferenceProbe r ((r ^ j.val : ℕ) : ZMod n) h x).card : ℝ) ≤ B)
    (side : Bool) (j : Fin D) (x : ZMod n) (s : Finset (ZMod n)) :
    weightedSiteProbe μ (translatedSegmentProbe (paletteSegmentAt n r j x) (paletteProbeShift shift side))
      s ≤ s.card * (M * B) := by
  classical
  let probe := translatedSegmentProbe (paletteSegmentAt n r j x) (paletteProbeShift shift side)
  change weightedSiteProbe μ probe s ≤ _
  induction s using Finset.induction_on with
  | empty => simp [weightedSiteProbe]
  | @insert a s ha ih =>
    have hOne : weightedSiteProbe μ probe {a} ≤ M * B := by
      have hh := palette_single_visit_le shift hShift μ hμ hM hWeight hOcc side j x a 0
      simpa only [weightedShiftVisits, translated, image_singleton, add_zero, weightedSiteProbe, probe] using hh
    rw [card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine le_trans ?_ (add_le_add ih hOne)
    unfold weightedSiteProbe
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← mul_add, ← Nat.cast_add]
    apply mul_le_mul_of_nonneg_left _ (hμ i)
    apply Nat.cast_le.mpr
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro y hy
    obtain ⟨hs,hp⟩ := mem_inter.mp hy
    rcases mem_insert.mp hs with he | hs
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_singleton.mpr he,hp⟩)
    · exact mem_union_left _ (mem_inter.mpr ⟨hs,hp⟩)

theorem PaletteSegmentEstimates.map_group [DecidableEq I] {m : ℕ}
    [Nonempty (Fin D)] [Nonempty (Fin m)] (slot : Fin D × Fin m × Fin 4 ↪ I)
    (h : PaletteSegmentEstimates (shift ∘ slot) (FiniteLaw.uniform (Fin D × Fin m × Fin 4)).weight
      rows cols D r ε) :
    PaletteSegmentEstimates shift (palettePathTypeLaw slot).weight rows cols D r ε := by
  have hAvg (f : I → ZMod n) (g : ZMod n → ℝ) (x : ZMod n) :
      shiftAverage f (palettePathTypeLaw slot).weight g x =
        shiftAverage (f ∘ slot) (FiniteLaw.uniform (Fin D × Fin m × Fin 4)).weight g x :=
    FiniteLaw.expect_map _ _ (fun i => g (x + f i))
  constructor
  · intro j x
    simp_rw [hAvg]
    exact h.row j x
  · intro j x
    simp_rw [hAvg]
    exact h.column j x

end HarmoniousTrees.Compact
