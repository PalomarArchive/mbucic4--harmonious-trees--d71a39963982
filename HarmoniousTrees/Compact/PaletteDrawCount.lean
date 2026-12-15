module

public import HarmoniousTrees.Compact.PaletteSampleLoad
public import HarmoniousTrees.Compact.PaletteTotalLoad

@[expose] public section

/-! The total traversal count for one type is independent of the start site. -/

namespace HarmoniousTrees.Compact

open Finset CycleTrades DenseExact TradeWalk

variable {n : ℕ} [NeZero n] {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]

theorem paletteDraw_total_load_le (shift : I → ZMod n) {r D : ℕ} (hr : 0 < r)
    (initial : FiniteLaw I) (groups : FiniteLaw A)
    (choose : A → ∀ j : Fin D, DigitPathGroup shift (r ^ j.val : ℕ))
    (forward : Bool) (start : ZMod n) (i : I) :
    let count (a : A) := ∑ j : Fin D,
      (((realisedWord shift (choose a j).word (sideVertex forward 0)).map traversalType).count i : ℝ)
    (∑ x, (paletteDrawLaw initial groups).expect (fun p =>
      pathLoad (realisedWord shift (paletteDrawWord shift r D choose p) (sideVertex forward start)) i x)) ≤
      2 * initial.weight i + r * groups.expect count := by
  classical
  intro count
  let draw := paletteDrawLaw (n := n) initial groups
  let occurrence (p : (A × ZMod n) × (I × I)) := (wordOccurrences (paletteDrawWord shift r D choose p) i : ℝ)
  have hTotal : (∑ x, draw.expect (fun p =>
      pathLoad (realisedWord shift (paletteDrawWord shift r D choose p) (sideVertex forward start)) i x)) =
      draw.expect occurrence := by
    unfold FiniteLaw.expect
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    rw [← mul_sum, total_realisedWord_load]
  have hEach (p : (A × ZMod n) × (I × I)) : occurrence p ≤
      (if p.2.1 = i then 1 else 0) + (if p.2.2 = i then 1 else 0) + r * count p.1.1 := by
    let gr (j : Fin D) : DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n)) := by
      simpa [nsmul_eq_mul] using choose p.1.1 j
    have hWord (j : Fin D) : (gr j).word = (choose p.1.1 j).word := by
      have hCast {d e : ZMod n} {g : DigitPathGroup shift d} {g' : DigitPathGroup shift e}
          (hde : d = e) (h : HEq g g') : g.word = g'.word := by
        subst e
        exact congrArg DigitPathGroup.word (eq_of_heq h)
      apply hCast (by simp [nsmul_eq_mul])
      dsimp only [gr]
      exact (cast_heq _ _).trans (cast_heq _ _)
    have hDigits := digitWord_occurrences_le shift 1 hr p.1.2.val gr i
    have hDigits' : (wordOccurrences (digitWord shift 1 r D p.1.2.val gr) i : ℝ) ≤ r * count p.1.1 := by
      simp_rw [count, realisedWord_type_count, ← hWord]
      exact_mod_cast hDigits
    change (wordOccurrences (p.2 :: digitWord shift 1 r D p.1.2.val gr) i : ℝ) ≤ _
    rw [wordOccurrences_cons]
    push_cast
    split_ifs <;> nlinarith
  have hAtom : initial.expect (fun j => if j = i then 1 else 0) = initial.weight i := by
    simp only [FiniteLaw.expect, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [hTotal]
  refine (draw.expect_le hEach).trans_eq ?_
  dsimp only [draw, paletteDrawLaw]
  rw [FiniteLaw.expect_pair]
  have hInitial (q : A × ZMod n) :
      (initial.pair initial).expect (fun p => (if p.1 = i then 1 else 0) +
        (if p.2 = i then 1 else 0) + r * count q.1) = 2 * initial.weight i + r * count q.1 := by
    rw [FiniteLaw.expect_pair]
    have hConst (j : I) :
        initial.expect (fun _ => if j = i then 1 else 0) = (if j = i then 1 else 0) :=
      initial.expect_const (if j = i then 1 else 0)
    simp only [FiniteLaw.expect_add, hConst, FiniteLaw.expect_const, hAtom]
    ring
  simp_rw [hInitial]
  rw [FiniteLaw.expect_pair]
  simp only [FiniteLaw.expect_const, FiniteLaw.expect_add, FiniteLaw.expect_mul_left]

end HarmoniousTrees.Compact
