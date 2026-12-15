module

public import HarmoniousTrees.Compact.ExactBlock
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

/-! A cyclic additive phase recurrence with finitely many excluded translations. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G] {k : ℕ}

private theorem phase_prefix_difference (r : Fin (k+1) → G) (hSum : ∑ i, r i = 0) :
    ∃ f : Fin (k+1) → G, ∀ i, f i-f ((finRotate (k+1)).symm i) = r i := by
  classical
  let f (i : Fin (k+1)) := ∑ j ∈ Iic i, r j
  refine ⟨f,fun i => ?_⟩
  by_cases h : i = 0
  · subst i
    have hPrev : (finRotate (k+1)).symm 0 = Fin.last k :=
      (finRotate (k+1)).symm_apply_eq.mpr (finRotate_last).symm
    have hTop : Iic (Fin.last k) = univ := by
      ext j
      simp [Fin.le_last]
    have hBot : Iic (0 : Fin (k+1)) = {0} := by
      ext j
      simp
    rw [hPrev]
    simp only [f,hTop,hBot,sum_singleton,hSum,sub_zero]
  · let p := (finRotate (k+1)).symm i
    have hPrev : (p : ℕ) = (i : ℕ)-1 := coe_finRotate_symm_of_ne_zero h
    have hLt : p < i := (finRotate_symm_lt_iff_ne_zero i).mpr h
    have hInterval : Iic i = insert i (Iic p) := by
      ext j
      simp only [mem_Iic,mem_insert]
      constructor
      · intro hji
        rcases lt_or_eq_of_le hji with hji | he
        · exact Or.inr (by omega)
        · exact Or.inl he
      · rintro (rfl | hp)
        · exact le_rfl
        · exact hp.trans hLt.le
    have hNot : i ∉ Iic p := by simpa only [mem_Iic] using not_le_of_gt hLt
    change f i-f p = _
    simp only [f, hInterval, sum_insert hNot, add_sub_cancel_right]

/-- Start with a prefix-sum solution, then translate all phases by a common value
avoiding the union of the translated forbidden sets. -/
theorem exists_cyclic_phases (r : Fin (k+1) → G) (hSum : ∑ i, r i = 0)
    (forbidden : Fin (k+1) → Finset G) (hFew : (∑ i, (forbidden i).card) < Fintype.card G) :
    ∃ f : Fin (k+1) → G, ∀ i,
      f i-f ((finRotate (k+1)).symm i) = r i ∧ f i ∉ forbidden i := by
  obtain ⟨base,hBase⟩ := phase_prefix_difference r hSum
  let bad := univ.biUnion (fun i => (forbidden i).image (fun a => a-base i))
  have hCard : bad.card < Fintype.card G := by
    apply card_biUnion_le.trans_lt
    exact (sum_le_sum (fun i (_ : i ∈ univ) => card_image_le)).trans_lt hFew
  have hPick : ∃ g : G, g ∉ bad := by
    by_contra! h
    exact (not_le_of_gt hCard) (by simpa using card_le_card (s := univ) (t := bad) (fun a _ => h a))
  obtain ⟨shift,hShift⟩ := hPick
  refine ⟨fun i => base i+shift,fun i => ⟨?_,?_⟩⟩
  · simpa only [add_sub_add_right_eq_sub] using hBase i
  · intro hi
    apply hShift
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨base i+shift,hi,by abel⟩⟩

end HarmoniousTrees.CompactDense
