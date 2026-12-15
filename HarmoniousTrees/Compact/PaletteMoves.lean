module

public import HarmoniousTrees.Compact.Segments

@[expose] public section

/-! Two initial random steps preserve the palette segment bounds. -/

namespace HarmoniousTrees.Compact

open Finset

variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype I]

noncomputable def shiftAverage (shift : I → G) (μ : I → ℝ) (f : G → ℝ) (x : G) : ℝ :=
  ∑ i, μ i * f (x + shift i)

omit [DecidableEq G] in
theorem shiftAverage_mono (shift : I → G) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    {f g : G → ℝ} (hfg : ∀ x, f x ≤ g x) (x : G) :
    shiftAverage shift μ f x ≤ shiftAverage shift μ g x :=
  sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hfg _) (hμ i))

omit [Fintype I] in
private theorem shiftSegment_image_add (r : ℕ) (x a step : G) :
    (shiftSegment r x step).image (fun y => y + a) = shiftSegment r (x + a) step := by
  rw [shiftSegment, image_image, shiftSegment]
  exact image_congr (fun j _ => by dsimp; abel)

theorem shiftAverage_segment_le (shift : I → G) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hTotal : ∑ i, μ i = 1) {r : ℕ} (step : G) (f : G → ℝ) (δ : ℝ)
    (hSegment : ∀ x, ∑ y ∈ shiftSegment r x step, f y ≤ δ) (x : G) :
    ∑ y ∈ shiftSegment r x step, shiftAverage shift μ f y ≤ δ := by
  classical
  simp only [shiftAverage]
  rw [sum_comm]
  calc
    _ ≤ ∑ i, μ i * δ := by
      apply sum_le_sum
      intro i _
      rw [← mul_sum, ← sum_image (add_left_injective (shift i)).injOn, shiftSegment_image_add]
      exact mul_le_mul_of_nonneg_left (hSegment _) (hμ i)
    _ = _ := by rw [← sum_mul, hTotal, one_mul]

/-- One row step followed by a column step costs at most the column segment bound.
In the reverse order, a hit at the middle vertex costs at most one additional bound. -/
theorem palette_two_step_deletion_bounds (shift : I → G) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hTotal : ∑ i, μ i = 1) (deletedRows deletedCols : Finset G) (r : ℕ) (step : G) (δ : ℝ) :
    let P := shiftAverage shift μ
    let Pstar := shiftAverage (fun i => -shift i) μ
    let A (x : G) : ℝ := if x ∈ deletedRows then 1 else 0
    let B (y : G) : ℝ := if y ∈ deletedCols then 1 else 0
    let u (x : G) := if x ∈ deletedRows then 0 else P B x
    let v := Pstar A
    (∀ x, ∑ y ∈ shiftSegment r x step, u y ≤ δ) →
    (∀ x, ∑ y ∈ shiftSegment r x step, v y ≤ δ) →
    (∀ x, ∑ y ∈ shiftSegment r x step, P v y ≤ δ) ∧
      ∀ x, ∑ y ∈ shiftSegment r x step, Pstar (P B) y ≤ 2 * δ := by
  dsimp only
  intro hU hV
  refine ⟨shiftAverage_segment_le shift μ hμ hTotal step _ δ hV, ?_⟩
  let A (x : G) : ℝ := if x ∈ deletedRows then 1 else 0
  let B (y : G) : ℝ := if y ∈ deletedCols then 1 else 0
  let u (x : G) := if x ∈ deletedRows then 0 else shiftAverage shift μ B x
  let Pstar := shiftAverage (fun i => -shift i) μ
  have hPoint (y : G) : shiftAverage shift μ B y ≤ A y + u y := by
    by_cases hy : y ∈ deletedRows
    · have hOne : shiftAverage shift μ B y ≤ shiftAverage shift μ (fun _ => 1) y :=
        shiftAverage_mono shift μ hμ (fun x => by by_cases hx : x ∈ deletedCols <;> simp [B, hx]) y
      simpa [shiftAverage, hTotal, A, u, hy] using hOne
    · simp [A, u, hy]
  have hAdd (y : G) : Pstar (fun x => A x + u x) y = Pstar A y + Pstar u y := by
    simp only [Pstar, shiftAverage, mul_add, sum_add_distrib]
  intro x
  change (∑ y ∈ shiftSegment r x step, Pstar (shiftAverage shift μ B) y) ≤ _
  calc
    _ ≤ ∑ y ∈ shiftSegment r x step, (Pstar A y + Pstar u y) :=
      sum_le_sum (fun y _ => (shiftAverage_mono _ μ hμ hPoint y).trans_eq (hAdd y))
    _ = _ + _ := sum_add_distrib
    _ ≤ δ + δ := add_le_add (hV x) (shiftAverage_segment_le _ μ hμ hTotal step u δ hU x)
    _ = _ := by ring

section Mass

variable [Fintype G]

/-- Restricting the starting sites can only decrease the mass that lands on
the deleted sites. On the whole group the mass equals the number deleted. -/
theorem total_shiftAverage_deletion_le (shift : I → G) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hTotal : ∑ i, μ i = 1) (starts deleted : Finset G) :
    (∑ x ∈ starts, shiftAverage shift μ (fun y => if y ∈ deleted then 1 else 0) x) ≤ deleted.card := by
  classical
  let f (y : G) : ℝ := if y ∈ deleted then 1 else 0
  have hf (y : G) : 0 ≤ f y := by dsimp [f]; split_ifs <;> norm_num
  have hMass (i : I) : ∑ x, f (x + shift i) = (deleted.card : ℝ) := by
    calc
      _ = ∑ y, f y := Fintype.sum_equiv (Equiv.addRight (shift i)) _ _ (fun _ => rfl)
      _ = _ := by dsimp [f]; rw [← sum_filter, filter_mem_eq_inter, univ_inter]; simp
  calc
    _ ≤ ∑ x, shiftAverage shift μ f x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ =>
      sum_nonneg (fun i _ => mul_nonneg (hμ i) (hf _)))
    _ = _ := by
      simp only [shiftAverage]
      rw [sum_comm]
      simp only [← mul_sum, hMass, ← sum_mul, hTotal, one_mul]

end Mass

end HarmoniousTrees.Compact
