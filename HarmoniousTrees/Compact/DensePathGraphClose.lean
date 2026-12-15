module

public import HarmoniousTrees.Compact.DensePathFullClose
public import HarmoniousTrees.Compact.DensePathInventory

@[expose] public section

/-! Restore all the selected paths in a partial labelling of the original tree.
A count of the lost sites bounds the number of exceptional pairs. -/

open Finset
open scoped BigOperators Classical symmDiff

namespace HarmoniousTrees.CompactDense

open DenseExact Compact HallPaige

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Nonempty I] {n : ℕ} [NeZero n]

set_option maxHeartbeats 700000 in
theorem rainbow_of_dense_path_residual (G : SimpleGraph V) [DecidableRel G.Adj] (hTree : G.IsTree)
    (hn : 20<n) (hN : Fintype.card V=n) (path : I × Fin 7 ↪ V)
    (hPath : ∀ (i : I) (j : Fin 6), G.Adj (path (i,j.castSucc)) (path (i,j.succ)))
    (hInternal : ∀ (i : I) j, 0<j.val → j.val<6 → G.degree (path (i,j))=2)
    (K : Finset (ZMod n)) (start : I ≃ K) (f : V → ZMod n)
    (hUpper : ∀ i, f (path (i,0))=(start i).val)
    (hLower : ∀ i, f (path (i,6))=(start i).val+3 • (2 : ZMod n))
    (hSlots : Function.Injective (densePathSlot K))
    (hZero : 0 ∉ K) (raw : CyclicParts n) (hPair : PathPairInj (raw 2))
    (shifts : Fin 3 → Fin 3 → Finset (ZMod n)) (hShiftZero : ∀ i j, 0 ∈ shifts i j)
    (hShift : ∀ i j, shifts i j ⊆ blockPartShifts n i j) (E : ℕ)
    (hSupply : ∀ M : SignedMenu n, signedMenuCompatible M shifts →
      ∃ choices : Finset (ZMod n),
        10*(12*(E+1))+2*(requestConflicts (univ : Finset (Fin 8)) exceptionalPart shifts).card < choices.card ∧
        ∀ z ∈ choices, ∀ i ∈ signedMenuActive M,
          signedMenuValue M i z ∈ raw (signedMenuPart M i))
    (b e : ℝ) (hGood : DenseExactSampleGood (flipThird (expandedPathSample raw)) b)
    (hSize : ∀ i, |((expandedPathSample raw i).card : ℝ) - (3*K.card : ℕ)| ≤ e)
    (hSmall : 78*((E : ℝ)+1)+e ≤ (n : ℝ)^(1-50*b)) :
    let S := (densePathInteriorVertices path)ᶜ
    let L := pathUnusedLabels path f
    let C := pathUnusedColours G path f
    DensePartial G S f → reservedColour G S 2 f ∉ denseUsedColours G S f →
    (∃ v ∈ S, f v=0) → (∀ x, densePathEven K x ∈ L) →
    (raw 0 \ K).card ≤ E → (raw 1 \ (L \ univ.image (densePathEven K))).card ≤ E →
    (pathColourPairSet (raw 2) 2 ∆ C).card ≤ E →
    ∃ label : V → ZMod n, IsRainbowBijection G label := by
  intro S L C hLabel hReserve hRoot hInside hKloss hLloss hCloss
  obtain ⟨D⟩ := split_dense_paths G path hPath hInternal
  obtain ⟨hL,hC,hSum⟩ := D.inventory hTree hN K start f hUpper hLower hLabel hReserve
  change L.card=5*K.card at hL
  change C.card=6*K.card at hC
  have hK : 0<K.card := by
    rw [← Fintype.card_coe,← Fintype.card_congr start]
    exact Fintype.card_pos
  have hCpos : C.Nonempty := card_pos.mp (by omega)
  obtain ⟨Z,W,hZ,hZSub,hW,hRest,hLost,hWloss,hTotal,hDecomp⟩ :=
    retain_pairs_with_remainder (raw 2) C 2 hCpos hPair
  have hZloss : (raw 2 \ Z).card ≤ E+1 := by
    have hh : (pathColourPairSet (raw 2) 2 \ C).card ≤ E := by
      rw [symmDiff_def] at hCloss
      exact (card_le_card subset_union_left).trans hCloss
    omega
  have hBudget : (pathRepairBan raw (protectedPathParts K L Z)).card + 4*W.card ≤ 12*(E+1) := by
    let X := raw 0 \ K
    let Y := raw 1 \ (L \ univ.image (densePathEven K))
    let P := raw 2 \ Z
    change (X ∪ Y ∪ P).card + 4*W.card ≤ _
    have h₁ := card_union_le X Y
    have h₂ := card_union_le (X ∪ Y) P
    change X.card ≤ E at hKloss
    change Y.card ≤ E at hLloss
    change P.card ≤ E+1 at hZloss
    omega
  have hSmall' : 6*((12*(E+1) : ℕ) : ℝ)+e+3*W.card ≤ (n : ℝ)^(1-50*b) := by
    have hw : (W.card : ℝ) ≤ 2*E+2 := by exact_mod_cast (show W.card ≤ 2*E+2 by omega)
    push_cast
    linarith only [hSmall,hw]
  have hMark : K ⊆ S.image f := by
    intro x hx
    obtain ⟨i,hi⟩ := start.surjective ⟨x,hx⟩
    have h : path (i,0) ∈ S := by simp [S,densePathInterior_iff]
    exact mem_image.mpr ⟨_,h,(hUpper i).trans (congrArg Subtype.val hi)⟩
  have hDisj : Disjoint K L := disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 (hMark hx))
  have hNoZero : 0 ∉ L := fun h => (mem_sdiff.mp h).2 (mem_image.mpr hRoot)
  obtain ⟨fill⟩ := close_dense_paths_with_exceptions hn K L C Z W hSlots hInside hDisj hL hC hZero hNoZero
    (hPair.mono hZ) hZSub hW hRest hTotal hDecomp hSum raw shifts hShiftZero hShift _ hSupply hBudget
    b e hGood hSize hSmall'
  let old (v : D.old) := f (D.vertices (.inl v))
  have hOld : Function.Injective old := fun u v h =>
    Sum.inl.inj (D.vertices.injective (hLabel.1 (D.old_mem u) (D.old_mem v) h))
  have hOldU (i : I) : old (D.upper i)=(start i).val := by
    change f (D.vertices (densePathVertexIndex D.upper D.lower i 0)) = _
    rw [D.path_vertices,hUpper]
  have hOldL (i : I) : old (D.lower i)=(start i).val+3 • (2 : ZMod n) := by
    change f (D.vertices (densePathVertexIndex D.upper D.lower i 6)) = _
    rw [D.path_vertices,hLower]
  have hOldFresh (v : D.old) : old v ∉ L :=
    fun h => (mem_sdiff.mp h).2 (mem_image_of_mem f (D.old_mem v))
  have hEdge (a : D.oldEdge) :
      old (D.ends a).1+old (D.ends a).2=edgeSum f (D.edges (.inl a)).val := by
    rw [D.old_edges,edgeSum_mk]
  have hOldC : Function.Injective (fun a => old (D.ends a).1+old (D.ends a).2) := by
    intro a b' h
    have he := hLabel.2 (D.old_edge_mem a) (D.old_edge_mem b') ((hEdge a).symm.trans (h.trans (hEdge b')))
    exact Sum.inl.inj (D.edges.injective (Subtype.ext he))
  have hCFresh (a : D.oldEdge) : old (D.ends a).1+old (D.ends a).2 ∉ C := by
    rw [hEdge]
    exact fun h => (mem_sdiff.mp h).2 (mem_image_of_mem _ (D.old_edge_mem a))
  obtain ⟨label,hRain,_⟩ := rainbow_from_dense_path_fill G hN D old hOld K L C start hOldU hOldL
    hOldFresh hOldC hCFresh fill
  exact ⟨label,hRain⟩

end
end HarmoniousTrees.CompactDense
