module

public import HarmoniousTrees.Compact.DensePathDamage
public import HarmoniousTrees.Compact.DensePathSampleBridge
public import HarmoniousTrees.Compact.DensePathBounds

@[expose] public section

/-! Apply the robust closing theorem to an aligned partial labelling, with the actual loss estimates. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

open PathDraw DenseExact

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Nonempty I]
  {T : SimpleGraph V} [DecidableRel T.Adj] {path : I × Fin 7 ↪ V} {A : Finset V}
  {n : ℕ} [NeZero n] {f : V → ZMod n} {d : ZMod n → PathCoin} {a b : ℝ}

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 6000 in
theorem PathState.close (H : PathState T path A d f) (hT : T.IsTree) (hN : Fintype.card V=n)
    (hPath : ∀ i (j : Fin 6), T.Adj (path (i,j.castSucc)) (path (i,j.succ)))
    (hI : ∀ i j, 0<j.val → j.val<6 → T.degree (path (i,j)) = 2)
    (hB : PathBounds n a b) (hM : 3*Fintype.card I = denseFinalSize n b)
    (hMenu : PathMenuSuccess densePathLabelSteps densePathUsedSteps densePathColorSteps
      ((denseFinalSize n b:ℝ)/n) d)
    (hExact : DenseExactSampleGood (pathZeroSumModel densePathLabelSteps densePathUsedSteps densePathColorSteps d) b)
    (hSize : ∀ i, |((sample d i).card:ℝ) - denseFinalSize n b| ≤ (n:ℝ)^(3/5:ℝ))
    (hCost : expense d T A f ≤ 204*denseSlack n b) :
    ∃ label : V → ZMod n, IsRainbowBijection T label := by
  let K := pathHeads path f
  let E := 500*denseSlack n b
  have hn := hB.long
  have hUp (i) : f (path (i,0)) = (H.start i).val := rfl
  have hLo (i) : f (path (i,6)) = (H.start i).val + 3 • (2 : ZMod n) := H.shift i 3
  obtain ⟨hLabel,hReserve⟩ := H.restrict hI
  obtain ⟨D⟩ := split_dense_paths T path hPath hI
  have hCard := (D.inventory hT hN K H.start f hUp hLo hLabel hReserve).2.1
  have hSizes : Sizes d (Fintype.card I) (denseSlack n b) :=
    sizes hB.large (by rw [hM]; exact hSize) hB.window
  have hOne : (1:ℝ) ≤ (denseSlack n b:ℝ) := by exact_mod_cast hB.positive
  have hRoom : 120*((E:ℝ)+1)+2176 ≤ (n:ℝ)*pathMenuProbability ((denseFinalSize n b:ℝ)/n)/4 := by
    dsimp only [E]
    push_cast
    linarith only [hOne,hB.menu]
  have hClose : 78*((E:ℝ)+1)+(n:ℝ)^(3/5:ℝ) ≤ (n:ℝ)^(1-50*b) := by
    dsimp only [E]
    push_cast
    linarith only [hOne,hB.smallCost,hB.window]
  have hp : 0 ≤ (denseFinalSize n b:ℝ)/n := by positivity
  refine rainbow_of_dense_path_residual T hT (by omega) hN path hPath hI K H.start f hUp hLo
    H.slots H.nonzero (densePathSample d) (densePathSample_pair_inj d (by omega)) _
    (zero_mem_path_menu_shifts _ _) densePath_menu_shifts_in_block_window E
    (densePathSample_supply d hn hp hMenu E hRoom)
    b _ ?_ ?_ hClose hLabel hReserve ?_ (fun x => (H.even_image x).2) ?_ ?_ ?_
  · rw [expanded_densePathSample]; exact hExact
  · rw [expanded_densePathSample,show K.card = Fintype.card I from H.head_count,hM]
    exact hSize
  · obtain ⟨r,hr,h0,_⟩ := H.zero
    exact ⟨r,hr,h0⟩
  · exact (H.heads_lost hSizes).trans (by unfold E; omega)
  · exact H.labels_lost.trans (by unfold E; omega)
  · rw [densePathSample_colours]
    exact (H.colours_lost hSizes hCard).trans (by have := hB.positive; unfold E; omega)

end

end HarmoniousTrees.CompactDense
