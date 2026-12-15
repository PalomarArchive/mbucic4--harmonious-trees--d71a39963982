module

public import HarmoniousTrees.Compact.DenseLeafBranch
public import HarmoniousTrees.Compact.WindowMulti
public import HarmoniousTrees.Compact.MarkedPalette

@[expose] public section

/-! Reduction to dense trees with few distinct leaf parents. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

noncomputable section

open Filter Compact

theorem eventually_dense_leaf_branch :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n] (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
      [Fintype (skeletonVertices T)], T.IsTree →
      (n:ℝ)^(1-denseExponent) ≤ (Fintype.card (skeletonVertices T):ℝ) →
      (n:ℝ)^(1-2*denseExponent) ≤ ((denseLeafParents T).card:ℝ) →
      ∃ label : Fin n → ZMod n, IsRainbowBijection T label :=
  eventually_dense_leaf_combine (a := denseExponent) (b₀ := 1/10000) (b₁ := 1/100000000)
    (by norm_num [denseExponent]) (by norm_num [denseExponent]) (by norm_num [denseExponent])
    le_rfl (by norm_num) eventually_dense_dispersed_mark_bound

def DensePathCompletion : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n] (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    [Fintype (skeletonVertices T)], T.IsTree →
    (n:ℝ)^(1-denseExponent) ≤ (Fintype.card (skeletonVertices T):ℝ) →
    ((denseLeafParents T).card:ℝ) ≤ (n:ℝ)^(1-2*denseExponent) →
    ∃ label : Fin n → ZMod n, IsRainbowBijection T label

theorem dense_of_paths (paths : DensePathCompletion) : Compact.DenseCompletion := by
  unfold Compact.DenseCompletion
  apply eventually_atTop.1
  unfold DensePathCompletion at paths
  filter_upwards [eventually_dense_leaf_branch,paths,eventually_ge_atTop (2:ℕ)] with n hL hP hn
  intro T hT hI
  have : NeZero n := ⟨by omega⟩
  let : Fintype (skeletonVertices T) := Fintype.ofFinite _
  have hc : Fintype.card (skeletonVertices T) = (ActiveMass.nonleaves T).card := by
    rw [← Nat.card_eq_fintype_card, skeleton_eq_nonleaves T hT.connected hn]
    change Nat.card ↥(ActiveMass.nonleaves T) = _
    exact Nat.card_eq_fintype_card.trans (Fintype.card_coe _)
  rw [← hc] at hI
  rcases le_total ((denseLeafParents T).card:ℝ) ((n:ℝ)^(1-2*denseExponent)) with h|h
  · exact hP T hT hI h
  · exact hL T hT hI h

theorem finiteTrees_of_paths (paths : DensePathCompletion) : MainTheoremOnFiniteTrees :=
  finiteTrees_of_dense (dense_of_paths paths)

end

end HarmoniousTrees.CompactDense
