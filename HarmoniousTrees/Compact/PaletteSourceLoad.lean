module

public import HarmoniousTrees.Compact.PaletteDeficitMass
public import HarmoniousTrees.Compact.PaletteGroupModel

@[expose] public section

/-! Apply the raw path estimates to mass carried by the actual live source sites. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact CycleTrades

variable {n D M : ℕ} [NeZero n] {I U : Type*}
variable [Fintype I] [DecidableEq I] [Fintype U] [Nonempty (Fin D)] [Nonempty (Fin M)]

theorem paletteRaw_live_source_load_le (shift : I → ZMod n) {r : ℕ} (hr : 0 < r)
    (slot : Fin D × Fin M × Fin 4 ↪ I)
    (hStep : ∀ (j : Fin D) (k : Fin M),
      (shift (slot (j, k, 1)) - shift (slot (j, k, 0))) + (shift (slot (j, k, 3)) - shift (slot (j, k, 2))) =
        ((r ^ j.val : ℕ) : ZMod n))
    (forward : Bool) (place : U → ZMod n) (hPlace : Function.Injective place)
    (mass : ZMod n → ℝ) (hMass : ∀ x, 0 ≤ mass x) {H : ℝ} (hH : 0 ≤ H)
    (hSegment : ∀ j : Fin D, ∀ b, ∑ x ∈ shiftSegment r b ((r ^ j.val : ℕ) : ZMod n),
      (if x ∈ (univ : Finset U).image place then mass x else 0) ≤ H) (i : I) (x : ZMod n) :
    let initial := palettePathTypeLaw slot
    let groups := FiniteLaw.product (fun _ : Fin D => FiniteLaw.uniform (Fin M))
    let choose := paletteDigitGroups shift r slot hStep
    let law := paletteDrawLaw initial groups
    (∑ s, mass (place s) * law.expect (fun p =>
      pathLoad (realisedWord shift (paletteDrawWord shift r D choose p) (sideVertex forward (place s))) i x)) ≤
      (2 + 16 * (D : ℝ) ^ 2) * H * initial.weight i := by
  classical
  intro initial groups choose law
  let full (y : ZMod n) := if y ∈ (univ : Finset U).image place then mass y else 0
  let load y p := pathLoad (realisedWord shift (paletteDrawWord shift r D choose p) (sideVertex forward y)) i x
  have hFull (y : ZMod n) : 0 ≤ full y := by
    dsimp only [full]
    split_ifs <;> first | exact hMass y | rfl
  have he : (∑ s, mass (place s) * law.expect (load (place s))) =
      law.expect (fun p => ∑ y, full y * load y p) := by
    rw [← sum_live_source_weights place hPlace mass (fun y => law.expect (load y))]
    change (∑ y, full y * law.expect (load y)) = _
    simp only [FiniteLaw.expect, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
  change (∑ s, mass (place s) * law.expect (load (place s))) ≤ _
  rw [he]
  exact weighted_palette_draw_load_of_groups shift hr slot hStep forward i x full hFull hH hSegment

theorem paletteRaw_unit_segment (r : ℕ) (place : U → ZMod n) (step centre : ZMod n) :
    (∑ x ∈ shiftSegment r centre step, if x ∈ (univ : Finset U).image place then (1 : ℝ) else 0) ≤
      r + 1 := by
  classical
  have h : (∑ x ∈ shiftSegment r centre step, if x ∈ (univ : Finset U).image place then (1 : ℝ) else 0) ≤
      ∑ _x ∈ shiftSegment r centre step, (1 : ℝ) :=
    sum_le_sum (fun x _ => by split_ifs <;> norm_num)
  refine h.trans ?_
  simp only [sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (card_image_le.trans_eq (card_range (r + 1)) :
    (shiftSegment r centre step).card ≤ r + 1)

end HarmoniousTrees.Compact
