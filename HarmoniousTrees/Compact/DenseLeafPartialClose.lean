module

public import HarmoniousTrees.Compact.DenseLeafClose
public import HarmoniousTrees.Compact.DenseVertexStep

@[expose] public section

/-! Close a leaf reserve directly from the preliminary forest state. -/

open Finset
open scoped Classical symmDiff

namespace HarmoniousTrees.CompactDense

open DenseExact HallPaige

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} [NeZero n]

theorem close_dense_leaf_partial (T : SimpleGraph V) [DecidableRel T.Adj] (hTree : T.IsTree)
    (hN : Fintype.card V=n) (pending : Finset V) (parent : pending → ↑(pendingᶜ : Finset V))
    (hParent : Function.Injective parent) (hLeaf : ∀ v : pending, IsLeafAt T v.val (parent v).val)
    (f : V → ZMod n) (hLabel : DensePartial T pendingᶜ f)
    (hReserve : reservedColour T pendingᶜ 1 f ∉ denseUsedColours T pendingᶜ f)
    (hRoots : ∃ r ∈ (pendingᶜ : Finset V), f r=0) (hMarks : ∀ v : pending, f (parent v) ≠ 0)
    (raw : CyclicParts n) (b : ℝ) (hExact : DenseExactSampleGood (flipThird raw) b)
    (hClose : ∀ i, (denseLeafClosingParts T pending parent f i).card = pending.card →
      ((raw i ∆ denseLeafClosingParts T pending parent f i).card : ℝ) ≤ (n : ℝ)^(1-50*b)) :
    ∃ label : V → ZMod n, IsRainbowBijection T label ∧ ∀ v ∉ pending, label v=f v := by
  have hEdges : (leafCoreGraph T pending).edgeFinset=denseUsedEdges T pendingᶜ := by
    ext e
    induction e using Sym2.inductionOn with
    | _ v w =>
      rw [(leafCoreGraph T pending).mem_edgeFinset, SimpleGraph.mem_edgeSet, denseUsedEdges_mk]
      simp only [leafCoreGraph, mem_compl]
  have hColour : HasDistinctEdgeSums (leafCoreGraph T pending) f := by
    intro e he e' he' hh
    exact hLabel.2 (hEdges ▸ (leafCoreGraph T pending).mem_edgeFinset.mpr he)
      (hEdges ▸ (leafCoreGraph T pending).mem_edgeFinset.mpr he') hh
  have hUnused : reservedColour T pendingᶜ 1 f ∉ (leafCoreGraph T pending).edgeFinset.image (edgeSum f) := by
    rw [hEdges]
    exact hReserve
  exact rainbow_from_robust_leaf_sample T hTree hN pending parent hParent hLeaf f hLabel.1 hColour hUnused
    hRoots hMarks raw b hExact hClose

end

end HarmoniousTrees.CompactDense
