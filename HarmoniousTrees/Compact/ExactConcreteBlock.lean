module

public import HarmoniousTrees.Compact.ExactPlacedBlocks
public import HarmoniousTrees.Compact.ExactSigns
public import HarmoniousTrees.Compact.ExactBlockAssembly

@[expose] public section

/-! Use the explicit two-matchings construction on an arbitrary balanced finite block. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

open DenseExact HallPaige

noncomputable section

variable {n : ℕ} [NeZero n]

theorem request_conflicts_card_le {J : Type*} [DecidableEq J]
    (requests : Finset J) (part : J → Fin 3) (shifts : Fin 3 → Fin 3 → Finset (ZMod n))
    (B : ℕ) (hShift : ∀ i j, (shifts i j).card ≤ B) :
    (requestConflicts requests part shifts).card ≤ requests.card^2*B := by
  let P := (requests ×ˢ requests).filter (fun ij => ij.1 ≠ ij.2)
  have hP : P.card ≤ requests.card^2 :=
    (card_le_card (filter_subset _ _)).trans_eq (by rw [card_product,pow_two])
  apply card_biUnion_le.trans
  refine (sum_le_sum (fun ij (_ : ij ∈ P) => card_image_le.trans (hShift _ _))).trans ?_
  rw [sum_const]
  change P.card*B ≤ _
  exact Nat.mul_le_mul_right B hP

theorem place_balanced_block_from_menu (available forbidden block : Triple (ZMod n))
    (hBal : BalancedZero block) (hZero0 : 0 ∉ block 0) (hZero1 : 0 ∉ block 1)
    (hBlock : ∀ i, flipThird block i ⊆ forbidden i) (hSmall : 8*(block 0).card < n)
    (shifts : Fin 3 → Fin 3 → Finset (ZMod n)) (D : ℕ)
    (hZero : ∀ i j, 0 ∈ shifts i j) (hShift : ∀ i j, shifts i j ⊆ blockPartShifts n i j)
    (hShiftD : ∀ i j, (shifts i j).card ≤ D)
    (hSupply : ∀ M : SignedMenu n, signedMenuCompatible M shifts →
      ∃ choices : Finset (ZMod n),
        10*tripleSize forbidden+2*((6*(block 0).card)^2*D) < choices.card ∧
        ∀ z ∈ choices, ∀ i ∈ signedMenuActive M, signedMenuValue M i z ∈ available (signedMenuPart M i)) :
    ∃ P : Triple (ZMod n),
      (∀ i, P i ⊆ flipThird available i \ flipThird forbidden i) ∧ tripleSize P ≤ 6*(block 0).card ∧
      PerfectZeroSumMatching P ∧ PerfectZeroSumMatching (fun i => P i ∪ block i) := by
  let m := (block 0).card
  let F := flipThird block
  have hCard (i : Fin 3) : (F i).card = m := (flipThird_card block i).trans (hBal.1 i)
  let enum (i : Fin 3) : Fin m ≃ F i :=
    Fintype.equivOfCardEq (by simpa using (hCard i).symm)
  let values (i : Fin 3) (j : Fin m) := (enum i j : ZMod n)
  have hValues (i : Fin 3) : Function.Injective (values i) :=
    fun j l he => (enum i).injective (Subtype.ext he)
  have hImages : coordinateImages values = F := by
    funext i
    ext x
    constructor
    · intro hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact (enum i j).property
    · intro hx
      exact mem_image.mpr ⟨(enum i).symm ⟨x,hx⟩,mem_univ _,
        congrArg Subtype.val ((enum i).apply_symm_apply ⟨x,hx⟩)⟩
  have hSum : ∑ j, (values 0 j+values 1 j-values 2 j) = 0 := by
    apply zero_sum_coordinateImages values hValues
    rw [show (fun i => univ.image (values i)) = coordinateImages values from rfl,hImages,
      show flipThird F = block from flipThird_involutive block]
    exact hBal
  by_cases hTiny : m ≤ 1
  · have hFMatch : PerfectSumMatching F := by
      rw [← hImages]
      refine perfectSumMatching_of_coordinateImages values hValues (fun j => ?_)
      have hAll : (univ : Finset (Fin m)) = {j} := by
        ext i
        simp only [mem_univ,mem_singleton,true_iff]
        apply Fin.ext
        have hi := i.isLt
        have hj := j.isLt
        omega
      rw [hAll,sum_singleton] at hSum
      exact sub_eq_zero.mp hSum
    have hP : PerfectZeroSumMatching block := by
      rw [← show flipThird F = block from flipThird_involutive block]
      exact (sum_matching_flip F).mpr hFMatch
    have hEmpty : PerfectZeroSumMatching (fun _ : Fin 3 => (∅ : Finset (ZMod n))) := by
      convert perfect_tripleUnion (∅ : Finset Unit) (fun _ => block) (by simp)
        (by simp [Set.PairwiseDisjoint,Set.Pairwise]) using 1
      funext i
      simp [tripleUnion]
    refine ⟨fun _ => ∅,by simp,by simp [tripleSize],hEmpty,by simpa using hP⟩
  · let k := m-1
    have hK : 1 ≤ k := by dsimp only [k]; omega
    have hSize : k+1=m := by dsimp only [k]; omega
    let f (i : Fin 3) (j : Fin (k+1)) := values i (Fin.cast hSize j)
    have hf (i : Fin 3) : Function.Injective (f i) := (hValues i).comp (Fin.cast_injective hSize)
    have hfImages : coordinateImages f = coordinateImages values := by
      funext i
      ext x
      simp only [coordinateImages,mem_image,mem_univ,true_and]
      exact ⟨fun ⟨j,h⟩ => ⟨Fin.cast hSize j,h⟩,
        fun ⟨j,h⟩ => ⟨Fin.cast hSize.symm j,by simpa [f] using h⟩⟩
    have hfSum : ∑ j, (f 0 j+f 1 j-f 2 j) = 0 := by
      have hReindex := Fintype.sum_equiv (finCongr hSize)
        (fun j => f 0 j+f 1 j-f 2 j) (fun j => values 0 j+values 1 j-values 2 j) (fun _ => rfl)
      exact hReindex.trans hSum
    let banned := (univ : Finset (Fin 3)).biUnion forbidden
    have hBan : banned.card ≤ tripleSize forbidden := card_biUnion_le
    have hForbid (i : Fin 3) (j : Fin (k+1)) : f i j ∈ banned :=
      mem_biUnion.mpr ⟨i,mem_univ _,hBlock i (enum i (Fin.cast hSize j)).property⟩
    have hN0 (j : Fin (k+1)) : f 0 j ≠ 0 := fun h =>
      hZero0 (h ▸ (enum 0 (Fin.cast hSize j)).property)
    have hN1 (j : Fin (k+1)) : f 1 j ≠ 0 := fun h =>
      hZero1 (h ▸ (enum 1 (Fin.cast hSize j)).property)
    have hfSupply (M : SignedMenu n) (hM : signedMenuCompatible M shifts) :
        ∃ choices : Finset (ZMod n), 10*banned.card +
          2*(requestConflicts (univ : Finset (Fin 6 × Fin (k+1))) (fun q => blockSitePart q.1) shifts).card < choices.card ∧
          ∀ z ∈ choices, ∀ i ∈ signedMenuActive M, signedMenuValue M i z ∈ available (signedMenuPart M i) := by
      obtain ⟨C,hC,hGood⟩ := hSupply M hM
      have hCount := request_conflicts_card_le (univ : Finset (Fin 6 × Fin (k+1)))
        (fun q => blockSitePart q.1) shifts D hShiftD
      rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hCount
      have hNum := hCount.trans_eq (show (6*(k+1))^2*D = (6*m)^2*D by rw [hSize])
      refine ⟨C,?_,hGood⟩
      exact (Nat.add_le_add (Nat.mul_le_mul_left 10 hBan) (Nat.mul_le_mul_left 2 hNum)).trans_lt hC
    obtain ⟨E,hE,hECard,hStandalone,hCombined⟩ := exists_placed_two_matchings f hK (by rwa [hSize]) hf
      hN0 hN1 hfSum available banned hForbid shifts hZero hShift hfSupply
    have hSet : ∀ i, E i ⊆ available i \ forbidden i := by
      intro i x hx
      obtain ⟨hA,hF⟩ := mem_sdiff.mp (hE i hx)
      exact mem_sdiff.mpr ⟨hA,fun h => hF (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)⟩
    refine ⟨flipThird E,fun i => ?_,?_ ,(sum_matching_flip E).mpr hStandalone,?_⟩
    · have h := flipThird_mono hSet i
      rwa [flipThird_sdiff] at h
    · rw [flipThird_size,tripleSize,Fin.sum_univ_three,hECard,hECard,hECard,hSize]
      omega
    · have h := (sum_matching_flip _).mpr hCombined
      rwa [hfImages,hImages,flipThird_union,flipThird_involutive] at h

end

end HarmoniousTrees.CompactDense
