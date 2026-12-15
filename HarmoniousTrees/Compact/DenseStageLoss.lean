module

public import HarmoniousTrees.Compact.DenseLeafSupply
public import HarmoniousTrees.Compact.PaletteExposure

@[expose] public section

/-! Initial conflicts are charged only once over the disjoint blocks. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} [NeZero n]

private theorem dense_block_conflicts {A : Type*} [DecidableEq A] (used : Finset A)
    (pool : ℕ → Finset A) (N : ℕ) (h : ∀ i j, i < j → j < N → Disjoint (pool i) (pool j)) :
    (∑ i ∈ range N, (used ∩ pool i).card) ≤ used.card := by
  let hit (i : ℕ) := used ∩ pool i
  have hDisj : ((range N : Finset ℕ) : Set ℕ).PairwiseDisjoint hit := by
    intro i hi j hj hne
    have hd : Disjoint (pool i) (pool j) := by
      rcases lt_or_gt_of_ne hne with ht | ht
      · exact h i j ht (mem_range.mp hj)
      · exact (h j i ht (mem_range.mp hi)).symm
    exact hd.mono inter_subset_right inter_subset_right
  change (∑ i ∈ range N, (hit i).card) ≤ _
  rw [← card_biUnion hDisj]
  exact card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_left)

theorem dense_total_stage_loss (T : SimpleGraph V) [DecidableRel T.Adj] (hTree : T.IsAcyclic)
    (start : Finset V) (f : V → ZMod n) (labels colours : ℕ → Finset (ZMod n))
    (short : ℕ → ℕ) (N : ℕ)
    (hL : ∀ i j, i < j → j < N → Disjoint (labels i) (labels j))
    (hC : ∀ i j, i < j → j < N → Disjoint (colours i) (colours j)) :
    (∑ i ∈ range N, denseStageLoss T start f labels colours short i) ≤
      (∑ i ∈ range N, short i) + 2 * start.card := by
  have hRows := (dense_block_conflicts (start.image f) labels N hL).trans card_image_le
  have hSub : denseUsedColours T start f ⊆ Compact.batchOldColours T start f := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    induction e using Sym2.inductionOn with
    | _ v w =>
      obtain ⟨ha,hv,hw⟩ := (denseUsedEdges_mk T start v w).mp he
      exact mem_image.mpr ⟨(v,w),mem_filter.mpr ⟨mem_product.mpr ⟨hv,hw⟩,ha⟩,rfl⟩
  have hCols := (dense_block_conflicts (denseUsedColours T start f) colours N hC).trans
    ((card_le_card hSub).trans (Compact.card_batchOldColours_le T hTree start f))
  simp only [denseStageLoss,sum_add_distrib]
  omega

theorem dense_total_shortfall (n N : ℕ) (demand plan : ℕ → ℕ) (δ : ℝ)
    (hSize : ∑ i ∈ range N, plan i ≤ n) :
    (∑ i ∈ range N, (denseStageShortfall n (demand i) (plan i) δ : ℝ)) ≤
      (∑ i ∈ range N, ((demand i - plan i : ℕ) : ℝ)) +
      N*((n : ℝ)/(denseDegreeCutoff n δ : ℝ)^2) + (n : ℝ)*(n : ℝ)^(-δ) := by
  let cut := (n : ℝ)/(denseDegreeCutoff n δ : ℝ)^2
  let ε := (n : ℝ)^(-δ)
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hCut : 0 ≤ cut := by unfold cut; positivity
  have hPoint (i : ℕ) :
      (denseStageShortfall n (demand i) (plan i) δ : ℝ) ≤
        ((demand i-plan i : ℕ) : ℝ)+cut+(plan i : ℝ)*ε := by
    rw [denseStageShortfall,Nat.cast_add,add_assoc]
    apply add_le_add le_rfl
    split_ifs with h
    · exact (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hε)).trans (le_add_of_nonneg_left hCut)
    · exact le_trans (not_le.mp h).le (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hε))
  refine (sum_le_sum (fun i _ => hPoint i)).trans ?_
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← sum_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hSize) hε)

end

end HarmoniousTrees.CompactDense
