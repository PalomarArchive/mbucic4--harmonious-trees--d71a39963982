module

public import HarmoniousTrees.Compact.PaletteReserveSegments
public import HarmoniousTrees.Compact.PaletteReserveAccounting
public import HarmoniousTrees.Compact.PaletteIncidenceSums
public import HarmoniousTrees.Compact.PaletteRepeatSurvival

@[expose] public section

/-! Pass from the preliminary deletions and new reserve visits to the final segment deficits. -/

namespace HarmoniousTrees.Compact

open Finset CycleTrades TradePlacement

variable {I G : Type*} [Fintype I] [AddCommGroup G] [DecidableEq G] {n : ℕ} [NeZero n]

theorem mem_translatedSegmentProbe (S : Finset G) (shift : I → G) (i : I) (y : G) :
    y ∈ translatedSegmentProbe S shift i ↔ y + shift i ∈ S := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    simpa only [add_assoc, neg_add_cancel, add_zero] using hx
  · exact fun h => mem_image.mpr ⟨y + shift i,h,by simp⟩

theorem weightedSiteProbe_mono (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (probe : I → Finset G) {s t : Finset G} (h : s ⊆ t) :
    weightedSiteProbe μ probe s ≤ weightedSiteProbe μ probe t := by
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (card_le_card (inter_subset_inter h (Subset.refl _)))) (hμ i)

theorem placed_entry_probe_le_history {N : ℕ} (cycles : Fin N → List (Edge I G))
    (history : Fin N → G) (side : Bool) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (probe : I → Finset G) :
    weightedSiteProbe μ probe ((placedPaletteEntries cycles history).map (paletteEntrySite side)).toFinset ≤
      historyScore (fun k _ => weightedShiftVisits (reserveCycleShapes cycles k side) μ probe) N history := by
  let empty : Bool → Finset G := fun _ => ∅
  have h := weightedSiteProbe_mono μ hμ probe (reserveCycleShapes_sites cycles history empty side)
  refine (h.trans (reserveSites_probe_le_history empty (reserveCycleShapes cycles) side μ hμ probe
    N history)).trans_eq ?_
  rw [show weightedSiteProbe μ probe (empty side) = 0 by simp [weightedSiteProbe,empty],zero_add]

private theorem deleted_compl_eq (s : Finset (ZMod n)) :
    deletedSiteIndicator (univ \ s) = (fun x => if x ∈ s then 1 else 0) := by
  funext x
  by_cases h : x ∈ s <;> simp [deletedSiteIndicator,h]

theorem palette_row_union_le (shift : I → ZMod n) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (S A B rows cols : Finset (ZMod n)) :
    (∑ x ∈ S, if x ∈ univ \ (A ∪ rows) then
      shiftAverage shift μ (deletedSiteIndicator (univ \ (B ∪ cols))) x else 0) ≤
    (∑ x ∈ S, if x ∈ A then 0 else shiftAverage shift μ (fun y => if y ∈ B then 1 else 0) x) +
      weightedSiteProbe μ (translatedSegmentProbe S (fun i => -shift i)) cols := by
  classical
  rw [deleted_compl_eq]
  simp only [mem_sdiff,mem_univ,true_and,ite_not]
  rw [row_segment_incidence_sum, row_segment_incidence_sum, weightedSiteProbe, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hμ i)
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro y hy
  obtain ⟨hm,hS,ha⟩ := mem_filter.mp hy
  rcases mem_union.mp hm with h | h
  · exact mem_union_left _ (mem_filter.mpr ⟨h,hS,fun hx => ha (mem_union_left _ hx)⟩)
  · exact mem_union_right _ (mem_inter.mpr ⟨h,(mem_translatedSegmentProbe ..).mpr
      (by simpa only [sub_eq_add_neg] using hS)⟩)

theorem palette_column_union_le (shift : I → ZMod n) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (S A rows : Finset (ZMod n)) :
    (∑ y ∈ S, shiftAverage (fun i => -shift i) μ (deletedSiteIndicator (univ \ (A ∪ rows))) y) ≤
    (∑ y ∈ S, shiftAverage (fun i => -shift i) μ (fun x => if x ∈ A then 1 else 0) y) +
      weightedSiteProbe μ (translatedSegmentProbe S shift) rows := by
  classical
  rw [deleted_compl_eq, column_segment_incidence_sum, column_segment_incidence_sum,
    weightedSiteProbe, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hμ i)
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x hx
  obtain ⟨hm,hS⟩ := mem_filter.mp hx
  rcases mem_union.mp hm with h | h
  · exact mem_union_left _ (mem_filter.mpr ⟨h,hS⟩)
  · exact mem_union_right _ (mem_inter.mpr ⟨h,(mem_translatedSegmentProbe ..).mpr hS⟩)

end HarmoniousTrees.Compact
