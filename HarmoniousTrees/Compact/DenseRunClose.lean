module

public import HarmoniousTrees.Compact.DenseRunExecute
public import HarmoniousTrees.Compact.DensePathEnd

@[expose] public section

/-! Extend the path labelling at the held leaves and invoke the complete residual construction. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

open PathDraw DenseExact

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {T : SimpleGraph V} [DecidableRel T.Adj] {r : V} {M n : ℕ}
  {L : TreeLayers T r M}

namespace CleanRuns

variable (P : CleanRuns L I) (H : HeldPair T)

variable [NeZero n] {d : ZMod n → PathCoin} {a b : ℝ} {g : V → ZMod n}

set_option maxRecDepth 4500 in
theorem restore (hr : r ∈ skeletonVertices T) (hForce : H.forced ⊆ L.core)
    (hB : PathBounds n a b) (hd : repairs ((denseFinalSize n b:ℝ)/n) d)
    (Q : P.Ready H d b g) :
    let A := insert H.w (insert H.v (P.expand (P.region H)))
    ∃ f, PathState T P.path A d f ∧ expense d T A f ≤ 204*denseSlack n b := by
  intro A
  let S := P.expand (P.region H)
  have hV : H.v ∉ S := fun h => P.expand_free H (Subset.refl _) h (mem_insert_self _ _)
  have hW : H.w ∉ S := fun h => P.expand_free H (Subset.refl _) h (mem_insert_of_mem (mem_singleton_self _))
  have hParents := P.parent_inside H hForce
  have hFee : expense d T S g ≤ 200*denseSlack n b := Q.cost
  have hRoom : ((3*(expense d T S g + 3):ℕ):ℝ) ≤
      (n:ℝ)*pathMenuProbability ((denseFinalSize n b:ℝ)/n)/2 := by
    have hOne : (1:ℝ) ≤ (denseSlack n b:ℝ) := by exact_mod_cast hB.positive
    have hc : (expense d T S g:ℝ) ≤ 200*(denseSlack n b:ℝ) := by exact_mod_cast hFee
    push_cast
    linarith only [hc,hB.menu,hOne]
  obtain ⟨f,hF,hOld,hReserve,hCost⟩ := finish_held hd Q.labelled H.first H.second hV hW H.different
    (P.expand_self _ hParents.1) (P.expand_self _ hParents.2) hRoom
  have hHead (i) : f (P.path (i,0)) = g (P.head i) := hOld _ (P.even_inside H i 0)
  have hZero : f r = 0 := (hOld _ (P.expand_self _ (P.root_mem H hr))).trans Q.zero
  refine ⟨f,⟨hF,hReserve,P.base_inside H,fun i j =>
    mem_insert_of_mem (mem_insert_of_mem (P.even_inside H i j)),?_,?_,⟨r,P.root_base,hZero,fun i => P.path_ne_root i 0⟩⟩,?_⟩
  · intro i j
    rw [hHead]
    exact (hOld _ (P.even_inside H i j)).trans (Q.shift i j)
  · intro i
    rw [hHead]
    exact Q.good i
  · exact hCost.trans (by have := hB.positive; exact (Nat.add_le_add_right hFee _).trans (by omega))

set_option maxRecDepth 5200 in
theorem finish [Nonempty I] (hT : T.IsTree) (hN : Fintype.card V=n)
    (hr : r ∈ skeletonVertices T) (hForce : H.forced ⊆ L.core)
    (hB : PathBounds n a b) (hM : 3*Fintype.card I = denseFinalSize n b)
    (hd : repairs ((denseFinalSize n b:ℝ)/n) d)
    (hMenu : PathMenuSuccess densePathLabelSteps densePathUsedSteps densePathColorSteps
      ((denseFinalSize n b:ℝ)/n) d)
    (hExact : DenseExactSampleGood (pathZeroSumModel densePathLabelSteps densePathUsedSteps densePathColorSteps d) b)
    (hSize : ∀ i, |((sample d i).card:ℝ) - denseFinalSize n b| ≤ (n:ℝ)^(3/5:ℝ))
    (Q : P.Ready H d b g) : ∃ label : V → ZMod n, IsRainbowBijection T label := by
  obtain ⟨f,hF,hCost⟩ := P.restore H hr hForce hB hd Q
  exact hF.close hT hN P.path_adj (fun i j _ _ => P.path_degree i j) hB hM hMenu hExact hSize hCost

end CleanRuns

end

end HarmoniousTrees.CompactDense
