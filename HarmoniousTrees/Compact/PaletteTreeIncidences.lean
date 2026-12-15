module

public import HarmoniousTrees.Compact.PaletteEdgeObservations
public import HarmoniousTrees.Compact.PaletteIncidenceSchedule
public import HarmoniousTrees.Compact.PaletteIncidenceSums

@[expose] public section

/-! The tree's deleted labels and colours are bounded by its exposed incidence scores. -/

namespace HarmoniousTrees.Compact

open Finset

variable {V I G : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable [AddCommGroup G] [DecidableEq G]

theorem palette_core_row_incidence_le (T : SimpleGraph V) [DecidableRel T.Adj]
    (sites : Finset V) (label : V → G) (parent : I → V)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (segment : Finset G) (removed : Finset G)
    (hRemoved : sites.image label ⊆ removed) :
    (∑ x ∈ segment, if x ∈ removed then 0 else
      shiftAverage (label ∘ parent) μ (fun y => if y ∈ batchOldColours T sites label then 1 else 0) x) ≤
      paletteIncidenceScore univ (paletteExposedEdges T sites) μ
        (fun i e => parent i ∉ e ∧ edgeSum label e - label (parent i) ∈ segment) := by
  classical
  rw [row_segment_incidence_sum]
  simp only [paletteIncidenceScore, Function.comp_apply]
  apply sum_le_sum
  intro i _
  let good (e : Sym2 V) := parent i ∉ e ∧ edgeSum label e - label (parent i) ∈ segment
  let candidates := (paletteExposedEdges T sites).filter good
  have hInc (e : Sym2 V) (he : e ∈ paletteExposedEdges T sites) (hp : parent i ∈ e) :
      edgeSum label e - label (parent i) ∈ removed := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨_, ha, hb⟩ := (mem_paletteExposedEdges T sites a b).mp he
      rw [Sym2.mem_iff] at hp
      rcases hp with h | h
      · have hEq : edgeSum label s(a, b) - label (parent i) = label b := by
          change label a + label b - label (parent i) = _
          rw [h, add_comm, add_sub_cancel_right]
        rw [hEq]
        exact hRemoved (mem_image_of_mem _ hb)
      · have hEq : edgeSum label s(a, b) - label (parent i) = label a := by
          change label a + label b - label (parent i) = _
          rw [h, add_sub_cancel_right]
        rw [hEq]
        exact hRemoved (mem_image_of_mem _ ha)
  have hSub :
      (batchOldColours T sites label).filter (fun y => y - label (parent i) ∈ segment ∧
        y - label (parent i) ∉ removed) ⊆ candidates.image (edgeSum label) := by
    intro y hy
    obtain ⟨hyUsed, hySeg, hyLive⟩ := mem_filter.mp hy
    rw [← paletteExposedEdges_colours T sites label] at hyUsed
    obtain ⟨e, he, rfl⟩ := mem_image.mp hyUsed
    exact mem_image.mpr ⟨e, mem_filter.mpr ⟨he, fun h => hyLive (hInc e he h), hySeg⟩, rfl⟩
  have hCard := (card_le_card hSub).trans card_image_le
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hCard) (hμ i)).trans_eq ?_
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const, sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases he : good e
  · rw [if_pos he, if_pos he]
  · rw [if_neg he, if_neg he]

theorem palette_core_column_incidence_le (sites : Finset V) (label : V → G)
    (parent : I → V) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (segment : Finset G) :
    (∑ y ∈ segment, shiftAverage (fun i => -label (parent i)) μ (fun x => if x ∈ sites.image label then 1 else 0) y) ≤
      paletteIncidenceScore univ sites μ (fun i x => label x + label (parent i) ∈ segment) := by
  classical
  have h := column_segment_incidence_sum (label ∘ parent) μ segment (sites.image label)
  simp only [Function.comp_apply] at h
  rw [h]
  unfold paletteIncidenceScore
  apply sum_le_sum
  intro i _
  let good (x : V) := label x + label (parent i) ∈ segment
  have hSub : ((sites.image label).filter (fun x => x + label (parent i) ∈ segment)) ⊆
      (sites.filter good).image label := by
    intro x hx
    obtain ⟨hLabel, hSeg⟩ := mem_filter.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hLabel
    exact mem_image.mpr ⟨v, mem_filter.mpr ⟨hv, hSeg⟩, rfl⟩
  have hCard := (card_le_card hSub).trans card_image_le
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hCard) (hμ i)).trans_eq ?_
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const, sum_filter]
  apply sum_congr rfl
  intro v _
  by_cases hv : good v
  · rw [if_pos hv, if_pos hv]
  · rw [if_neg hv, if_neg hv]

end HarmoniousTrees.Compact
