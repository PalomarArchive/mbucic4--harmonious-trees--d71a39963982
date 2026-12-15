module

public import HarmoniousTrees.Compact.PaletteSampling
public import HarmoniousTrees.Compact.PaletteRawLoad
public import HarmoniousTrees.Compact.PaletteGroupLaw
public import HarmoniousTrees.Compact.ProductTail

@[expose] public section

/-! Average the raw matching-cell load over the independent palette sample. -/

namespace HarmoniousTrees.Compact

open Finset CycleTrades DenseExact

variable {n : ℕ} [NeZero n] {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]

theorem weighted_palette_draw_load_le (shift : I → ZMod n) {r D : ℕ}
    (hr : 0 < r) (hD : 0 < D) (initial : FiniteLaw I) (groups : FiniteLaw A)
    (choose : A → ∀ j : Fin D, DigitPathGroup shift (r ^ j.val : ℕ))
    (forward : Bool) (i : I) (target : ZMod n) (mass : ZMod n → ℝ) (hMass : ∀ x, 0 ≤ mass x) (H : ℝ)
    (hSegment : ∀ j : Fin D, ∀ v, ∑ x ∈ shiftSegment r v ((r ^ j.val : ℕ) : ZMod n), mass x ≤ H) :
    let count (a : A) := ∑ j : Fin D,
      (((realisedWord shift (choose a j).word (sideVertex forward 0)).map traversalType).count i : ℝ)
    (paletteDrawLaw initial groups).expect (fun p => ∑ x, mass x * pathLoad
      (realisedWord shift (paletteDrawWord shift r D choose p) (sideVertex forward x)) i target) ≤
      (2 * initial.weight i + groups.expect count) * H := by
  intro count
  unfold paletteDrawLaw
  rw [FiniteLaw.expect_pair]
  refine ((groups.pair (FiniteLaw.uniform (ZMod n))).expect_le (g := fun a =>
    2 * H * initial.weight i + count a.1 * H) (fun a => ?_)).trans_eq ?_
  · exact weighted_palette_word_load_le shift hr hD initial forward a.2 (choose a.1) i target mass hMass H hSegment
  · rw [FiniteLaw.expect_pair]
    simp only [FiniteLaw.expect_const, FiniteLaw.expect_add, FiniteLaw.expect_mul_right]
    ring

private theorem product_expect_coordinate {V B : Type*} [Fintype V] [DecidableEq V] [Fintype B]
    (laws : V → FiniteLaw B) (j : V) (f : B → ℝ) :
    (FiniteLaw.product laws).expect (fun p => f (p j)) = (laws j).expect f := by
  have he : (FiniteLaw.product laws).map (fun (p : V → B) => p j) = laws j := by
    apply FiniteLaw.ext_weight
    intro x
    rw [← FiniteLaw.probability_atom, FiniteLaw.probability_map, CompactDense.product_coordinate_atom]
  change (FiniteLaw.product laws).expect (f ∘ fun p => p j) = _
  simpa only [he] using
    (FiniteLaw.expect_map (FiniteLaw.product laws) (fun (p : V → B) => p j) f).symm

omit [Fintype I] [DecidableEq I] in
theorem product_group_count_le {M D : ℕ} [Nonempty (Fin M)]
    (hM : 0 < M) (slot : Fin D × Fin M × Fin 4 ↪ I)
    (cost : Fin D → Fin M → ℝ) (i : I) {H : ℝ} (hH : 0 ≤ H)
    (hCost : ∀ j k, cost j k ≤ H)
    (hZero : ∀ j k, (∀ s, slot (j, k, s) ≠ i) → cost j k ≤ 0) :
    let groupLaw := FiniteLaw.product (fun _ : Fin D => FiniteLaw.uniform (Fin M))
    groupLaw.expect (fun p => ∑ j, cost j (p j)) ≤ (D : ℝ) * H / M := by
  intro groupLaw
  have he : groupLaw.expect (fun p => ∑ j, cost j (p j)) =
      ∑ j, (FiniteLaw.uniform (Fin M)).expect (cost j) := by
    simp only [FiniteLaw.expect, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    exact product_expect_coordinate (fun _ : Fin D => FiniteLaw.uniform (Fin M)) j (cost j)
  rw [he]
  have hPoint (j : Fin D) : (FiniteLaw.uniform (Fin M)).expect (cost j) ≤ H / M := by
    let fibre : Fin M × Fin 4 ↪ I := ⟨fun q => slot (j, q), fun q₁ q₂ he => congrArg Prod.snd (slot.injective he)⟩
    exact uniform_group_cost_le hM fibre i (cost j) hH (hCost j) (hZero j)
  exact (sum_le_sum (fun j _ => hPoint j)).trans_eq (by
    simp [nsmul_eq_mul, ← mul_div_assoc])

end HarmoniousTrees.Compact
