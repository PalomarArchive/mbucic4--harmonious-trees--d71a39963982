module

public import HarmoniousTrees.Compact.DensePathDistance
public import HarmoniousTrees.Compact.DensePathChargeList
public import HarmoniousTrees.Compact.DensePathUnpaired
public import HarmoniousTrees.Compact.DensePathFillGraph

@[expose] public section

/-! Finish all six-edge paths, including the unpaired colours.
The even positions reserved for ordinary paths stay inaccessible to the
exceptional repairs until their common matching is ready. -/

open Finset
open scoped Classical BigOperators symmDiff

namespace HarmoniousTrees.CompactDense

open DenseExact Compact HallPaige

noncomputable section

variable {n : ℕ} [NeZero n]

def protectedPathParts (K L Z : Finset (ZMod n)) : CyclicParts n :=
  pathRepairLeft K (L \ univ.image (densePathEven K)) Z

set_option maxHeartbeats 700000 in
theorem close_dense_paths_with_exceptions (hn : 20<n) (K L C Z W : Finset (ZMod n))
    (hSlots : Function.Injective (densePathSlot K)) (hInside : ∀ x, densePathEven K x ∈ L)
    (hDisj : Disjoint K L) (hL : L.card=5*K.card) (hC : C.card=6*K.card)
    (hZero : 0 ∉ K) (hZero' : 0 ∉ L) (hPair : PathPairInj Z)
    (hPairSub : pathColourPairSet Z 2 ⊆ C) (hW : W.Nonempty) (hRest : W=C \ pathColourPairSet Z 2)
    (hTotal : 2*Z.card+W.card=C.card)
    (hDecomp : (∑ z ∈ C,z)=2 • (∑ x ∈ Z,x)+Z.card • (2 : ZMod n)+∑ w ∈ W,w)
    (hSum : (∑ z ∈ C,z)=2 • ((∑ x ∈ K,x)+(∑ y ∈ L,y))+(3*K.card) • (2 : ZMod n))
    (raw : CyclicParts n)
    (shifts : Fin 3 → Fin 3 → Finset (ZMod n)) (hShiftZero : ∀ i j, 0 ∈ shifts i j)
    (hShift : ∀ i j, shifts i j ⊆ blockPartShifts n i j) (B : ℕ)
    (hSupply : ∀ M : SignedMenu n, signedMenuCompatible M shifts →
      ∃ choices : Finset (ZMod n),
        10*B+2*(requestConflicts (univ : Finset (Fin 8)) exceptionalPart shifts).card < choices.card ∧
        ∀ z ∈ choices, ∀ i ∈ signedMenuActive M,
          signedMenuValue M i z ∈ raw (signedMenuPart M i))
    (hBudget : (pathRepairBan raw (protectedPathParts K L Z)).card + 4*W.card ≤ B)
    (b e : ℝ) (hGood : DenseExactSampleGood (flipThird (expandedPathSample raw)) b)
    (hSize : ∀ i, |((expandedPathSample raw i).card : ℝ) - (3*K.card : ℕ)| ≤ e)
    (hSmall : 6*(B : ℝ)+e+3*W.card ≤ (n : ℝ)^(1-50*b)) :
    Nonempty (DensePathFill K L C) := by
  obtain ⟨hEven,hDouble⟩ := path_unpaired_charge_sum K L Z W C hC hTotal hDecomp hSum
  obtain ⟨qs,hSet,hN,hLen,hCharge⟩ :=
    exists_dense_path_charge_list hn W hW hEven (pathResidualSum K L Z) hDouble
  let S := protectedPathParts K L Z
  let P := univ.image (densePathEven K)
  have hP : P ⊆ L := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact hInside j
  have hFree : Disjoint (S 1) P := by
    change Disjoint (L \ P) P
    exact disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  have hFull : S 1 ∪ P = L := sdiff_union_of_subset hP
  have hBudget' : (pathRepairBan raw S).card + 8*qs.length ≤ B := by
    change (pathRepairBan raw S).card + 4*W.card ≤ B at hBudget
    omega
  obtain ⟨A,hSeq,hLoss,hBal⟩ := eliminate_dense_path_charges raw shifts hShiftZero hShift B hSupply qs S hBudget'
  have hSum' : pathResidualSum (A 0) (A 1 ∪ P) (A 2)=0 :=
    hSeq.restored_sum P hFree hBal (by rw [hFull]; exact hCharge)
  have hr := hSeq.restore P hFree
  obtain ⟨hSub,hK,hL',hZ'⟩ := hr.remaining
  change (A 0).card + qs.length = K.card at hK
  change (A 1 ∪ P).card + 5*qs.length = (S 1 ∪ P).card at hL'
  rw [hFull] at hL'
  change (A 2).card + 2*qs.length = Z.card at hZ'
  have hKsub : A 0 ⊆ K := hSub 0
  have hLsub : A 1 ∪ P ⊆ L := hFull ▸ (show A 1 ∪ P ⊆ S 1 ∪ P from hSub 1)
  have hDisj' := hDisj.mono hKsub hLsub
  have hSlots' := densePathSlot_restrict hKsub hSlots
  have hProtected (x : A 0 × Fin 2) : densePathEven (A 0) x ∈ P :=
    mem_image.mpr ⟨(⟨x.1.val,hKsub x.1.property⟩,x.2),mem_univ _,rfl⟩
  have hEven' (x : A 0 × Fin 2) : densePathEven (A 0) x ∈ A 1 ∪ P :=
    mem_union_right _ (hProtected x)
  have hLSize : (A 1 ∪ P).card = 5*(A 0).card := by omega
  have hZSize : (A 2).card = 3*(A 0).card := by omega
  have hCount (i) : |((expandedPathSample raw i).card : ℝ) - (3*(A 0).card : ℕ)| ≤ e+3*W.card := by
    have h₁ : (A 0).card ≤ K.card := by omega
    have h₂ : K.card ≤ (A 0).card + W.card := by omega
    have h₁' : ((A 0).card : ℝ) ≤ K.card := by exact_mod_cast h₁
    have h₂' : (K.card : ℝ) ≤ (A 0).card + (W.card : ℝ) := by exact_mod_cast h₂
    obtain ⟨hl,hu⟩ := abs_le.mp (hSize i)
    push_cast at hl hu ⊢
    rw [abs_le]
    constructor <;> linarith
  have hDist := densePath_repair_distance raw A P (hFree.mono_left (hSeq.remaining.1 1))
    hProtected hDisj' hSlots' hLSize hZSize hCount
  have hBudgetR : ((pathRepairBan raw A).card : ℝ) ≤ B := by exact_mod_cast hLoss.trans hBudget'
  obtain ⟨slots,hValues,hSep,hMatch⟩ := ordinary_path_matching_of_residual (A 0) (A 1 ∪ P) (A 2)
    hSlots' hEven' hDisj' hLSize hZSize hSum' (fun h => hZero (hKsub h)) (fun h => hZero' (hLsub h))
    (expandedPathSample raw) b hGood (fun i => (hDist i).trans (by linarith only [hBudgetR,hSmall]))
  have hBase := densePathFill_of_matching _ _ _ hEven' (hPair.mono (hSub 2)) slots hValues hSep hMatch
  have hSep' : Disjoint (pathChargeColours qs).toFinset (pathColourPairSet Z 2) := by
    rw [hSet,hRest]
    exact disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  have hFill := hr.fill hPair hN hSep' hBase
  change Nonempty (DensePathFill K (S 1 ∪ P) ((pathChargeColours qs).toFinset ∪ pathColourPairSet Z 2)) at hFill
  rwa [hFull,hSet,hRest,sdiff_union_of_subset hPairSub] at hFill

end
end HarmoniousTrees.CompactDense
