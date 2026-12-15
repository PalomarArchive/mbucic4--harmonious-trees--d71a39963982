module

public import HarmoniousTrees.Compact.PaletteMoves
public import HarmoniousTrees.FiniteExpectations

@[expose] public section

/-! The two-step transition law used before the digit words. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact

variable {G I : Type*} [AddCommGroup G] [Fintype I]

def initialStepShift (shift : I → G) (forward : Bool) (p : I × I) : G :=
  if forward then shift p.1 - shift p.2 else -shift p.1 + shift p.2

noncomputable def doubleAverage (shift : I → G) (μ : I → ℝ) (forward : Bool) (f : G → ℝ) : G → ℝ :=
  if forward then shiftAverage shift μ (shiftAverage (fun i => -shift i) μ f)
    else shiftAverage (fun i => -shift i) μ (shiftAverage shift μ f)

theorem expect_initialStepShift (shift : I → G) (law : FiniteLaw I) (forward : Bool) (f : G → ℝ) (x : G) :
    (law.pair law).expect (fun p => f (x + initialStepShift shift forward p)) =
      doubleAverage shift law.weight forward f x := by
  rw [FiniteLaw.expect_pair]
  unfold FiniteLaw.expect
  cases forward
  · simp only [initialStepShift, doubleAverage, Bool.false_eq_true, ite_false, shiftAverage, add_assoc]
  · simp only [initialStepShift, doubleAverage, ite_true, shiftAverage, sub_eq_add_neg, add_assoc]

theorem doubleAverage_agrees (shift : I → G) (μ : I → ℝ) (f : G → ℝ) (x : G) :
    doubleAverage shift μ false f x = doubleAverage shift μ true f x := by
  simp only [doubleAverage, Bool.false_eq_true, ite_false, ite_true, shiftAverage, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [show x + -shift j + shift i = x + shift i + -shift j by abel]
  ring

variable {n : ℕ} [NeZero n]

/-- After the first two random steps, the expected tests from one word
position over all digit repetitions cost at most one segment bound. -/
theorem expected_initial_steps_digit_probe {s k r : ℕ} (hs : 0 < s) (hk : k * s ≤ n) (hkr : k ≤ r + 1)
    (shift : I → ZMod n) (law : FiniteLaw I) (forward : Bool) (base offset : ZMod n)
    (f : ZMod n → ℝ) (hf : ∀ x, 0 ≤ f x) (H : ℝ)
    (hSegment : ∀ z, ∑ x ∈ shiftSegment r z (s : ZMod n), doubleAverage shift law.weight forward f x ≤ H) :
    let step : ZMod n := if forward then s else -(s : ZMod n)
    (law.pair law).expect (fun p => ∑ t ∈ range k,
      f (base + initialStepShift shift forward p + offset + t • step)) ≤ H := by
  classical
  let step : ZMod n := if forward then s else -(s : ZMod n)
  let Q := doubleAverage shift law.weight forward f
  change (law.pair law).expect (fun p => ∑ t ∈ range k,
    f (base + initialStepShift shift forward p + offset + t • step)) ≤ H
  have hExpect : (law.pair law).expect (fun p => ∑ t ∈ range k,
      f (base + initialStepShift shift forward p + offset + t • step)) =
      ∑ t ∈ range k, Q (base + offset + t • step) := by
    unfold FiniteLaw.expect
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    have he (p : I × I) : base + initialStepShift shift forward p + offset + t • step =
        base + offset + t • step + initialStepShift shift forward p := by abel
    simp only [he]
    exact expect_initialStepShift shift law forward f _
  rw [hExpect]
  have hQ (x : ZMod n) : 0 ≤ Q x := by
    rw [show Q x = (law.pair law).expect (fun p => f (x + initialStepShift shift forward p)) from
      (expect_initialStepShift shift law forward f x).symm]
    exact sum_nonneg (fun p _ => mul_nonneg ((law.pair law).nonnegative _) (hf _))
  cases forward
  · have he : step = -(s : ZMod n) := rfl
    rw [he]
    exact (sum_cast_negative_segment_le hs hk hkr _ Q hQ).trans (hSegment _)
  · have he : step = (s : ZMod n) := rfl
    rw [he]
    exact (sum_cast_segment_le hs hk hkr _ Q hQ).trans (hSegment _)

end HarmoniousTrees.Compact
