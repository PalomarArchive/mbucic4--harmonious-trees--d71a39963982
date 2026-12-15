module

public import HarmoniousTrees.Compact.CyclicFibres
public import HarmoniousTrees.TradePlacement

@[expose] public section

/-! Possible values of the reserved missing colour when the last nonleaf is labelled. -/

namespace HarmoniousTrees.Compact

open Finset

variable {n : ℕ} [NeZero n]

noncomputable def affineValues (a c : ZMod n) : Finset (ZMod n) :=
  (range (addOrderOf a)).image (fun j => c + j • a)

omit [NeZero n] in
theorem card_affineValues_le (a c : ZMod n) : (affineValues a c).card ≤ addOrderOf a :=
  card_image_le.trans_eq (card_range _)

theorem mem_affineValues (a c x : ZMod n) : c + a * x ∈ affineValues a c := by
  apply mem_image.mpr
  refine ⟨x.val % addOrderOf a, mem_range.mpr (Nat.mod_lt _ (addOrderOf_pos a)), ?_⟩
  rw [mod_addOrderOf_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]

private theorem affineVal_diff_dvd (a c x y : ZMod n) (he : c + a * x = c + a * y)
    (hLe : x.val ≤ y.val) : addOrderOf a ∣ y.val - x.val := by
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
  rw [nsmul_eq_mul, Nat.cast_sub hLe, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_mul]
  rw [mul_comm y, mul_comm x, add_left_cancel he, sub_self]

private theorem eq_of_affine_and_quotient (a c x y : ZMod n) (he : c + a * x = c + a * y)
    (hQ : x.val / addOrderOf a = y.val / addOrderOf a) (hLe : x.val ≤ y.val) : x = y := by
  let s := addOrderOf a
  have hs : 0 < s := addOrderOf_pos a
  have hx := Nat.mod_add_div x.val s
  have hy := Nat.mod_add_div y.val s
  have hEq : x.val / s = y.val / s := hQ
  rw [← hEq] at hy
  have hLt : y.val - x.val < s := by
    have hm := Nat.mod_lt y.val hs
    omega
  have hDvd : s ∣ y.val - x.val := affineVal_diff_dvd a c x y he hLe
  apply ZMod.val_injective n
  by_contra hne
  have hPos : 0 < y.val - x.val := by omega
  exact (not_le_of_gt hLt) (Nat.le_of_dvd hPos hDvd)

theorem affine_colour_fibre_card_le (a c b : ZMod n) :
    ((univ : Finset (ZMod n)).filter (fun x => c + a * x = b)).card ≤ n / addOrderOf a := by
  classical
  let s := addOrderOf a
  have hs : 0 < s := addOrderOf_pos a
  have hDvd : s ∣ n := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])
  let F := (univ : Finset (ZMod n)).filter (fun x => c + a * x = b)
  let code (x : F) : Fin (n / s) :=
    ⟨x.val.val / s, (Nat.div_lt_iff_lt_mul hs).mpr (by rw [Nat.div_mul_cancel hDvd]; exact x.val.val_lt)⟩
  have hInj : Function.Injective code := by
    intro x y h
    have hX := (mem_filter.mp x.property).2
    have hY := (mem_filter.mp y.property).2
    have hQ : x.val.val / s = y.val.val / s := congrArg Fin.val h
    apply Subtype.ext
    rcases le_total x.val.val y.val.val with hLe | hLe
    · exact eq_of_affine_and_quotient a c _ _ (hX.trans hY.symm) hQ hLe
    · exact (eq_of_affine_and_quotient a c _ _ (hY.trans hX.symm) hQ.symm hLe).symm
  simpa only [F, Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective code hInj

/-- Only old colours in the attainable class can collide with the reserved colour. -/
theorem affine_colour_preimage_card_le (a c : ZMod n) (B : Finset (ZMod n)) :
    ((univ : Finset (ZMod n)).filter (fun x => c + a * x ∈ B)).card ≤
      (B ∩ affineValues a c).card * (n / addOrderOf a) := by
  classical
  have hSet : (univ : Finset (ZMod n)).filter (fun x => c + a * x ∈ B) =
      (B ∩ affineValues a c).biUnion (fun b => univ.filter (fun x => c + a * x = b)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_inter]
    constructor
    · exact fun h => ⟨_, ⟨h, mem_affineValues a c x⟩, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact hb.1
  rw [hSet]
  apply card_biUnion_le.trans
  simpa only [sum_const, smul_eq_mul] using
    sum_le_sum (fun b (_ : b ∈ B ∩ affineValues a c) => affine_colour_fibre_card_le a c b)

/-- After the colour counts on the attainable class are controlled, the final
nonleaf label can be chosen by counting the excluded residues. -/
theorem exists_palette_missing_label (oldRows oldColours neighbours : Finset (ZMod n)) (c : ZMod n) (w : ℕ)
    (hCount : oldRows.card + neighbours.card * oldColours.card +
      (oldColours ∩ affineValues (-(w : ZMod n)) c).card * (n / addOrderOf (-(w : ZMod n))) +
      neighbours.card * (w + 1) < n) :
    ∃ z : ZMod n, z ∉ oldRows ∧ c - (w : ZMod n) * z ∉ oldColours ∧
      ∀ a ∈ neighbours, z + a ∉ oldColours ∧ z + a ≠ c - (w : ZMod n) * z := by
  classical
  let badOld := TradePlacement.badShifts neighbours oldColours
  let badReserved := univ.filter (fun z : ZMod n => c + (-(w : ZMod n)) * z ∈ oldColours)
  let badNew := neighbours.biUnion (fun a => univ.filter (fun z : ZMod n =>
    ((w + 1 : ℕ) : ZMod n) * z + 0 = c - a))
  have hOld : badOld.card ≤ neighbours.card * oldColours.card := TradePlacement.card_badShifts_le _ _
  have hReserved := affine_colour_preimage_card_le (-(w : ZMod n)) c oldColours
  have hNew : badNew.card ≤ neighbours.card * (w + 1) := by
    apply card_biUnion_le.trans
    simpa only [sum_const, smul_eq_mul] using sum_le_sum (fun a (_ : a ∈ neighbours) =>
      CompactDense.nat_affine_fibre_card_le (Nat.zero_lt_succ w) 0 (c - a))
  let bad := ((oldRows ∪ badOld) ∪ badReserved) ∪ badNew
  have hBad : bad.card < n := by
    apply (card_union_le _ _).trans_lt
    have hTwo := card_union_le (oldRows ∪ badOld) badReserved
    have hOne := card_union_le oldRows badOld
    change badReserved.card ≤ _ at hReserved
    omega
  have hBad' : bad.card < (univ : Finset (ZMod n)).card := by
    simpa only [card_univ, ZMod.card] using hBad
  obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card hBad'
  refine ⟨z, fun h => hz (by simp [bad, h]), ?_, ?_⟩
  · intro h
    have h' : z ∈ badReserved := by
      simpa only [badReserved, mem_filter, mem_univ, true_and, neg_mul, ← sub_eq_add_neg] using h
    exact hz (by simp [bad, h'])
  · intro a ha
    constructor
    · intro h
      have h' : z ∈ badOld := mem_image.mpr ⟨(z + a, a), mem_product.mpr ⟨h, ha⟩, by
        simp only [Prod.fst, Prod.snd, add_sub_cancel_right]⟩
      exact hz (by simp [bad, h'])
    · intro h
      have he : ((w + 1 : ℕ) : ZMod n) * z + 0 = c - a := by
        push_cast
        linear_combination h
      have h' : z ∈ badNew := mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨mem_univ _, he⟩⟩
      exact hz (by simp [bad, h'])

theorem missing_colour_order_lower {w I C : ℕ} (hw : 0 < w) (hDeg : w * I ≤ C * n) :
    I ≤ C * addOrderOf (-(w : ZMod n)) := by
  let g := n.gcd w
  have hg : 0 < g := Nat.gcd_pos_of_pos_right n hw
  rw [addOrderOf_neg, ZMod.addOrderOf_coe w (NeZero.ne n)]
  change I ≤ C * (n / g)
  apply Nat.le_of_mul_le_mul_left _ hg
  calc
    _ ≤ w * I := Nat.mul_le_mul_right _ (Nat.gcd_le_right _ hw)
    _ ≤ C * n := hDeg
    _ = C * ((n / g) * g) := congrArg (C * ·)
      (Nat.div_mul_cancel (show g ∣ n from Nat.gcd_dvd_left n w)).symm
    _ = _ := by ac_rfl

end HarmoniousTrees.Compact
