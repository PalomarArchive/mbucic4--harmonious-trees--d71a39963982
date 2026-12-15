module

public import HarmoniousTrees.Compact.PathAffineCatalogue
public import HarmoniousTrees.Compact.PathParameters
public import HarmoniousTrees.Compact.SignedMenuChoices

@[expose] public section

/-! Convert a signed menu's pointwise comparisons into path-mark compatibility. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {n : ℕ} [NeZero n]

theorem path_footprint_offsets_card_le (steps colorSteps : Finset (ZMod n))
    (hSteps : steps.card ≤ 4) (hColors : colorSteps.card ≤ 2) :
    (pathFootprintOffsets steps colorSteps).card ≤ 73 := by
  have hBlock : (blockingOffsets steps).card ≤ 16 :=
    (card_blockingOffsets_le steps).trans (Nat.pow_le_pow_left hSteps _)
  have hColor : (blockingOffsets colorSteps).card ≤ 4 :=
    (card_blockingOffsets_le colorSteps).trans (Nat.pow_le_pow_left hColors _)
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (card_union_le _ _).trans
  have hImage (d : ZMod n) :
      ((insert 0 (blockingOffsets steps)).image (fun u => u-d)).card ≤ 17 :=
    card_image_le.trans ((card_insert_le _ _).trans (by omega))
  have hUnion : (steps.biUnion (fun d => (insert 0 (blockingOffsets steps)).image (fun u => u-d))).card ≤ 68 := by
    refine card_biUnion_le.trans ((sum_le_sum (fun x _ => hImage x)).trans ?_)
    rw [sum_const]
    change steps.card*17 ≤ 68
    exact Nat.mul_le_mul_right 17 hSteps
  omega

def pathMenuShifts (steps colorSteps : Finset (ZMod n)) (i j : Fin 3) : Finset (ZMod n) :=
  if i=0 ∧ j=0 then insert 0 ((blockingOffsets steps).image Neg.neg)
  else if i=0 ∧ j=1 then insert 0 (steps.image Neg.neg)
  else if i=2 ∧ j=2 then insert 0 ((blockingOffsets colorSteps).image Neg.neg)
  else {0}

theorem path_menu_shifts_card (steps colorSteps : Finset (ZMod n)) (hSteps : steps.card ≤ 4)
    (hColors : colorSteps.card ≤ 2) (i j : Fin 3) : (pathMenuShifts steps colorSteps i j).card ≤ 17 := by
  have hBlock : (blockingOffsets steps).card ≤ 16 :=
    (card_blockingOffsets_le steps).trans (Nat.pow_le_pow_left hSteps _)
  have hColor : (blockingOffsets colorSteps).card ≤ 4 :=
    (card_blockingOffsets_le colorSteps).trans (Nat.pow_le_pow_left hColors _)
  unfold pathMenuShifts
  split_ifs
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans hBlock) _)
  · exact (card_insert_le _ _).trans ((Nat.add_le_add_right (card_image_le.trans hSteps) _).trans (by decide))
  · exact (card_insert_le _ _).trans ((Nat.add_le_add_right (card_image_le.trans hColor) _).trans (by decide))
  · simp

theorem zero_mem_path_menu_shifts (steps colorSteps : Finset (ZMod n)) (i j : Fin 3) :
    0 ∈ pathMenuShifts steps colorSteps i j := by
  unfold pathMenuShifts
  split_ifs <;> simp

theorem path_menu_affine_sites_compatible (steps colorSteps : Finset (ZMod n)) (M : SignedMenu n)
    (x : ZMod n) (hX : x ∈ signedMenuTrials M (pathMenuShifts steps colorSteps)) :
    let S := pathAffineSites (signedMenuActive M) (signedMenuSlope M) (signedMenuOffset M) (signedMenuPart M) x
    (S 0).card+(S 1).card+(S 2).card ≤ 10 ∧
    Disjoint (S 0) (suppressLabelMarks steps (S 0) (S 1)) ∧
    Disjoint (S 2) (suppressColorMarks colorSteps (S 2)) := by
  let S := pathAffineSites (signedMenuActive M) (signedMenuSlope M) (signedMenuOffset M) (signedMenuPart M) x
  have hAt (i : Fin 3) {z : ZMod n} (hz : z ∈ S i) :
      ∃ j ∈ signedMenuActive M, signedMenuPart M j = i ∧ signedMenuValue M j x = z := by
    obtain ⟨j,hj,hv⟩ := mem_image.mp hz
    exact ⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2,hv⟩
  have hConflict {i j : Fin 10} (hi : i ∈ signedMenuActive M) (hj : j ∈ signedMenuActive M)
      (hne : i ≠ j) {δ : ZMod n}
      (hδ : δ ∈ pathMenuShifts steps colorSteps (signedMenuPart M i) (signedMenuPart M j)) :
      signedMenuValue M i x - signedMenuValue M j x ≠ δ :=
    signed_menu_trial_no_conflict _ _ hi hj hne hδ hX
  refine ⟨?_,disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
  · rw [← Fin.sum_univ_three (fun i => (S i).card)]
    calc
      _ ≤ ∑ i : Fin 3, ((signedMenuActive M).filter (fun j => signedMenuPart M j=i)).card :=
        sum_le_sum (fun i _ => card_image_le)
      _ = (signedMenuActive M).card := by
        simp only [card_eq_sum_ones, sum_filter]
        rw [sum_comm]
        simp
      _ ≤ _ := (card_le_card (subset_univ _)).trans_eq (by simp)
  · intro z hz hz'
    obtain ⟨i,hi,hiPart,hiValue⟩ := hAt 0 hz
    rcases mem_union.mp hz' with h | h
    · obtain ⟨u,hu,hd⟩ := mem_biUnion.mp h
      obtain ⟨d,hd,he⟩ := mem_image.mp hd
      obtain ⟨j,hj,hjPart,hjValue⟩ := hAt 0 hu
      have hNe : i ≠ j := by
        rintro rfl
        have hD : d ≠ 0 := (mem_erase.mp hd).1
        apply hD
        linear_combination he+hjValue-hiValue
      have hShift : -d ∈ pathMenuShifts steps colorSteps (signedMenuPart M j) (signedMenuPart M i) := by
        simp only [hiPart,hjPart,pathMenuShifts,true_and,ite_true]
        exact mem_insert_of_mem (mem_image_of_mem _ hd)
      exact hConflict hj hi hNe.symm hShift (by linear_combination hjValue-hiValue+he)
    · obtain ⟨u,hu,hd⟩ := mem_biUnion.mp h
      obtain ⟨d,hd,he⟩ := mem_image.mp hd
      obtain ⟨j,hj,hjPart,hjValue⟩ := hAt 1 hu
      have hNe : i ≠ j := by rintro rfl; exact (by decide : (0 : Fin 3) ≠ 1) (hiPart.symm.trans hjPart)
      have hShift : -d ∈ pathMenuShifts steps colorSteps (signedMenuPart M i) (signedMenuPart M j) := by
        rw [hiPart,hjPart]
        change -d ∈ insert 0 (steps.image Neg.neg)
        exact mem_insert_of_mem (mem_image_of_mem _ hd)
      exact hConflict hi hj hNe hShift (by linear_combination hiValue-hjValue-he)
  · intro z hz hz'
    obtain ⟨i,hi,hiPart,hiValue⟩ := hAt 2 hz
    obtain ⟨u,hu,hd⟩ := mem_biUnion.mp hz'
    obtain ⟨d,hd,he⟩ := mem_image.mp hd
    obtain ⟨j,hj,hjPart,hjValue⟩ := hAt 2 hu
    have hNe : i ≠ j := by
      rintro rfl
      have hD : d ≠ 0 := (mem_erase.mp hd).1
      apply hD
      linear_combination he+hjValue-hiValue
    have hShift : -d ∈ pathMenuShifts steps colorSteps (signedMenuPart M j) (signedMenuPart M i) := by
      rw [hiPart,hjPart]
      change -d ∈ insert 0 ((blockingOffsets colorSteps).image Neg.neg)
      exact mem_insert_of_mem (mem_image_of_mem _ hd)
    exact hConflict hj hi hNe.symm hShift (by linear_combination hjValue-hiValue+he)

end

end HarmoniousTrees.CompactDense
