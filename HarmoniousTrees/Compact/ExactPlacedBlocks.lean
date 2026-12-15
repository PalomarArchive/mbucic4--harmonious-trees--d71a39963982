module

public import HarmoniousTrees.Compact.ExactBlockSeparation
public import HarmoniousTrees.Compact.ExactPhases
public import HarmoniousTrees.Compact.MenuRepair

@[expose] public section

/-! Place the explicit two-matching block using a signed affine catalogue. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

open Compact DenseExact

noncomputable section

variable {n k : ℕ} [NeZero n]

def blockPartShifts (n : ℕ) (i j : Fin 3) : Finset (ZMod n) :=
  if (i=0 ∧ j≠2) ∨ (j=0 ∧ i≠2) then blockLabelWindow n
  else if i=2 ∧ j=2 then {0,2,-2} else {0}

private theorem block_slot_shift_eq (i j : Fin 6) :
    blockConflictShifts (n := n) i j = blockPartShifts n (blockSitePart i) (blockSitePart j) := rfl

private def blockFreshSite (i : Fin 3) (r : Fin 2) : Fin 6 := ![![0,2],![1,3],![4,5]] i r

private theorem part_of_blockFreshSite (i : Fin 3) (r : Fin 2) : blockSitePart (blockFreshSite i r) = i := by
  fin_cases i <;> fin_cases r <;> rfl

private theorem blockFreshSite_injective (i : Fin 3) : Function.Injective (blockFreshSite i) := by
  intro r s h
  fin_cases i <;> fin_cases r <;> fin_cases s <;> first | rfl | contradiction

private theorem blockFreshSite_value (P : BlockPlan (Fin (k+1)) (ZMod n)) (i : Fin 3)
    (r : Fin 2) (j : Fin (k+1)) :
    (blockSlotForm P (blockFreshSite i r,j)).eval P.slot = P.fresh i (r,j) := by
  rw [blockSlotForm_eval]
  fin_cases i <;> fin_cases r <;> rfl

private theorem block_slot_support_nonempty (p : Equiv.Perm (Fin (k+1))) (hPrev : ∀ j, p j ≠ j)
    (f : Fin 6 × Fin (k+1)) : (intFormSupport (slotCoeff p f)).Nonempty := by
  rcases f with ⟨u,j⟩
  have hPos (x : Fin (k+1)) (hx : positiveSlot p (u,j) = some x) :
      x ∈ intFormSupport (slotCoeff p (u,j)) := by
    rw [mem_intFormSupport,(slotCoeff_eq_one_iff p hPrev _ _).mpr hx]
    decide
  have hNeg (x : Fin (k+1)) (hx : negativeSlot p (u,j) = some x) :
      x ∈ intFormSupport (slotCoeff p (u,j)) := by
    rw [mem_intFormSupport,(slotCoeff_eq_neg_one_iff p hPrev _ _).mpr hx]
    decide
  fin_cases u
  · exact ⟨p j,hPos _ rfl⟩
  · exact ⟨j,hPos _ rfl⟩
  · exact ⟨p j,hPos _ rfl⟩
  · exact ⟨p (p j),hNeg _ rfl⟩
  · exact ⟨j,hPos _ rfl⟩
  · exact ⟨p j,hPos _ rfl⟩

theorem exists_placed_two_matchings (input : Fin 3 → Fin (k+1) → ZMod n)
    (hK : 1 ≤ k) (hLarge : 8*(k+1) < n)
    (hInj : ∀ i, Function.Injective (input i))
    (hFirst : ∀ j, input 0 j ≠ 0) (hSecond : ∀ j, input 1 j ≠ 0)
    (hSum : ∑ j, (input 0 j+input 1 j-input 2 j) = 0)
    (available : Triple (ZMod n)) (forbidden : Finset (ZMod n)) (hInput : ∀ i j, input i j ∈ forbidden)
    (shifts : Fin 3 → Fin 3 → Finset (ZMod n))
    (hZero : ∀ i j, 0 ∈ shifts i j) (hShift : ∀ i j, shifts i j ⊆ blockPartShifts n i j)
    (hSupply : ∀ M : SignedMenu n, signedMenuCompatible M shifts →
      ∃ choices : Finset (ZMod n),
        10*forbidden.card+2*(requestConflicts (univ : Finset (Fin 6 × Fin (k+1)))
          (fun q => blockSitePart q.1) shifts).card < choices.card ∧
        ∀ z ∈ choices, ∀ i ∈ signedMenuActive M, signedMenuValue M i z ∈ available (signedMenuPart M i)) :
    ∃ E : Triple (ZMod n), (∀ i, E i ⊆ available i \ forbidden) ∧
      (∀ i, (E i).card = 2*(k+1)) ∧
      PerfectSumMatching E ∧ PerfectSumMatching (fun i => E i ∪ coordinateImages input i) := by
  let previous := (finRotate (k+1)).symm
  have hPrevious (j : Fin (k+1)) : previous j ≠ j := by
    by_cases h : j=0
    · subst j
      have hPrevZero : previous 0 = Fin.last k := (finRotate (k+1)).symm_apply_eq.mpr finRotate_last.symm
      rw [hPrevZero]
      intro he
      have ht := congrArg Fin.val he
      simp at ht
      omega
    · exact ne_of_lt ((finRotate_symm_lt_iff_ne_zero j).mpr h)
  let ban (j : Fin (k+1)) := insert (input 1 j) (blockLabelWindow n)
  have hBan (j : Fin (k+1)) : (ban j).card ≤ 8 := by
    apply (card_insert_le _ _).trans
    unfold blockLabelWindow
    have h : ({(0 : ZMod n),2,-2,4,-4,6,-6} : Finset (ZMod n)).card ≤ 7 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right
        ((card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right
          ((card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
            (Nat.add_le_add_right (card_singleton _).le _)) _)) _)) _)) _)) _)
    exact Nat.add_le_add_right h 1
  have hBanSum : (∑ j, (ban j).card) < Fintype.card (ZMod n) := by
    rw [ZMod.card]
    calc
      _ ≤ ∑ _j : Fin (k+1), 8 := sum_le_sum (fun j _ => hBan j)
      _ = 8*(k+1) := by simp [nsmul_eq_mul,mul_comm]
      _ < _ := hLarge
  obtain ⟨phase,hPhase⟩ := exists_cyclic_phases (fun j => input 0 j+input 1 j-input 2 j) hSum ban hBanSum
  let P : BlockPlan (Fin (k+1)) (ZMod n) := ⟨input,previous,phase,fun _ => 0,fun j => (hPhase j).1⟩
  obtain ⟨slot,hMembership,hDistinct⟩ := repair_from_signed_catalogue available forbidden
    (univ : Finset (Fin 6 × Fin (k+1))) (slotCoeff previous) (slotConstant P) (fun q => blockSitePart q.1)
    shifts (fun f _ => block_slot_support_nonempty previous hPrevious f)
    (fun f _ x => slotCoeff_abs_le_one previous f x)
    (fun x => (count_slot_coeff_occurrences previous x).trans (by decide))
    (fun u _ v _ hNe hCoeff δ hδ => block_equal_slopes_separate P hPrevious hFirst hSecond
      (fun j h => (hPhase j).2 (mem_insert_of_mem h))
      (fun j h => (hPhase j).2 (by change phase j = input 1 j at h; rw [h]; exact mem_insert_self _ _))
      hNe hCoeff ((block_slot_shift_eq (n := n) _ _).symm ▸ hShift _ _ hδ)) hSupply
  let Q : BlockPlan (Fin (k+1)) (ZMod n) := { P with slot := slot }
  have hEq (i : Fin 3) (r : Fin 2) (j : Fin (k+1)) :
      (intForm (slotCoeff previous (blockFreshSite i r,j)) (slotConstant P (blockFreshSite i r,j))).eval slot =
        Q.fresh i (r,j) := blockFreshSite_value Q i r j
  have hMem (i : Fin 3) (r : Fin 2) (j : Fin (k+1)) :
      Q.fresh i (r,j) ∈ available i ∧ Q.fresh i (r,j) ∉ forbidden := by
    simpa only [hEq,part_of_blockFreshSite] using hMembership (blockFreshSite i r,j) (mem_univ _)
  have hFreshInj (i : Fin 3) : Function.Injective (Q.fresh i) := by
    rintro ⟨r,j⟩ ⟨s,l⟩ he
    by_contra hNe
    have hNe' : (blockFreshSite i r,j) ≠ (blockFreshSite i s,l) := by
      intro h
      exact hNe (Prod.ext (blockFreshSite_injective i (congrArg Prod.fst h))
        (congrArg (fun p : Fin 6 × Fin (k+1) => p.2) h))
    apply hDistinct _ (mem_univ _) _ (mem_univ _) hNe' 0 (hZero _ _)
    simpa only [hEq] using sub_eq_zero.mpr he
  have hAway (i : Fin 3) : Disjoint (coordinateImages Q.fresh i) (coordinateImages input i) := by
    refine disjoint_left.mpr (fun x hx hx' => ?_)
    obtain ⟨⟨r,j⟩,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,hv⟩ := mem_image.mp hx'
    exact (hMem i r j).2 (hv ▸ hInput i v)
  obtain ⟨hAlone,hWith⟩ := Q.two_matchings hInj hFreshInj hAway
  refine ⟨coordinateImages Q.fresh,fun i x hx => ?_,fun i => ?_,hAlone,hWith⟩
  · obtain ⟨⟨r,j⟩,_,rfl⟩ := mem_image.mp hx
    exact mem_sdiff.mpr (hMem i r j)
  · rw [coordinateImages,card_image_of_injective _ (hFreshInj i)]
    simp

end

end HarmoniousTrees.CompactDense
