module

public import HarmoniousTrees.Compact.Taper

@[expose] public section

/-! Exact row and type effects of redistributing weights between shift types. -/

namespace HarmoniousTrees.Compact

open Finset
open scoped BigOperators

variable {G I : Type*} [AddCommGroup G] [Fintype G] [Fintype I]

noncomputable def transferredWeights (base : I → G → ℝ) (μ s : I → ℝ)
    (move : I → I → G → ℝ) (i : I) (x : G) : ℝ :=
  base i x + (∑ j, μ j * s i * move j i x) - (∑ j, μ i * s j * move i j x)

omit [AddCommGroup G] [Fintype G] in
theorem transferred_row_sum (base : I → G → ℝ) (μ s : I → ℝ)
    (move : I → I → G → ℝ) (x : G) :
    ∑ i, transferredWeights base μ s move i x = ∑ i, base i x := by
  simp only [transferredWeights, sum_add_distrib, sum_sub_distrib]
  rw [sum_comm (f := fun i j => μ j * s i * move j i x)]
  ring

omit [AddCommGroup G] in
theorem transferred_type_total (base : I → G → ℝ) (μ s : I → ℝ)
    (move : I → I → G → ℝ) (hMean : ∀ i j, ∑ x, move i j x = (Fintype.card G : ℝ))
    (i : I) :
    ∑ x, transferredWeights base μ s move i x =
      (∑ x, base i x) + (Fintype.card G : ℝ) * (s i * (∑ j, μ j) - μ i * (∑ j, s j)) := by
  simp only [transferredWeights, sum_sub_distrib, sum_add_distrib]
  rw [sum_comm (f := fun x j => μ j * s i * move j i x),
    sum_comm (f := fun x j => μ i * s j * move i j x)]
  simp only [← mul_sum, hMean]
  have hFirst : ∑ j, μ j * s i * (Fintype.card G : ℝ) = (∑ j, μ j) * (s i * (Fintype.card G : ℝ)) := by
    simp only [sum_mul, mul_assoc]
  have hSecond : ∑ j, μ i * s j * (Fintype.card G : ℝ) = μ i * (∑ j, s j) * (Fintype.card G : ℝ) := by
    simp only [sum_mul, mul_sum]
  rw [hFirst, hSecond]
  ring

/-- The transfer sets the total to the prescribed type weight exactly. -/
theorem transferred_type_exact (base : I → G → ℝ) (μ s β : I → ℝ)
    (move : I → I → G → ℝ) {N τ : ℝ}
    (hMean : ∀ i j, ∑ x, move i j x = (Fintype.card G : ℝ))
    (hBase : ∀ i, ∑ x, base i x = N * μ i) (hμ : ∑ i, μ i = 1)
    (hs : ∑ i, s i = N / (Fintype.card G : ℝ) - τ) (hβ : ∀ i, β i = τ * μ i + s i) (i : I) :
    ∑ x, transferredWeights base μ s move i x = (Fintype.card G : ℝ) * β i := by
  have hn : (Fintype.card G : ℝ) ≠ 0 := by positivity
  rw [transferred_type_total _ _ _ _ hMean, hBase, hμ, hs, hβ]
  field_simp
  ring

omit [Fintype G] in
/-- A column sees only differences between positions separated by the
difference of the two shifts. -/
theorem transferred_column_change (base : I → G → ℝ) (μ s : I → ℝ)
    (move : I → I → G → ℝ) (a : I → G) (y : G) :
    (∑ i, transferredWeights base μ s move i (y - a i)) - (∑ i, base i (y - a i)) =
      ∑ i, ∑ j, μ i * s j * (move i j (y - a j) - move i j (y - a i)) := by
  simp only [transferredWeights, sum_add_distrib, sum_sub_distrib, mul_sub]
  rw [sum_comm (f := fun i j => μ j * s i * move j i (y - a i))]
  ring

omit [Fintype G] in
theorem transferred_column_bound (base : I → G → ℝ) (μ s : I → ℝ)
    (move : I → I → G → ℝ) (a : I → G) (y : G) {C : ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hTotal : ∑ i, μ i = 1)
    (hMove : ∀ i j, |move i j (y - a j) - move i j (y - a i)| ≤ C) :
    |(∑ i, transferredWeights base μ s move i (y - a i)) - (∑ i, base i (y - a i))| ≤
      C * ∑ j, |s j| := by
  rw [transferred_column_change]
  let f (i j : I) := μ i * s j * (move i j (y - a j) - move i j (y - a i))
  change |∑ i, ∑ j, f i j| ≤ _
  have hTerm (i j : I) : |f i j| ≤ μ i * |s j| * C := by
    simp only [f, abs_mul, abs_of_nonneg (hμ i)]
    exact mul_le_mul_of_nonneg_left (hMove i j) (mul_nonneg (hμ i) (abs_nonneg _))
  calc
    _ ≤ ∑ i, |∑ j, f i j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : I, ∑ j : I, μ i * |s j| * C := sum_le_sum (fun i _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j _ => hTerm i j)))
    _ = ((∑ i, μ i) * (∑ j, |s j|)) * C := by
      simp only [sum_mul, mul_sum]
      exact sum_comm
    _ = _ := by rw [hTotal, one_mul, mul_comm]

omit [AddCommGroup G] [Fintype G] in
theorem transferred_sub (base : I → G → ℝ) (μ s t : I → ℝ)
    (move : I → I → G → ℝ) (i : I) (x : G) :
    transferredWeights base μ s move i x - transferredWeights base μ t move i x =
      transferredWeights (fun _ _ => 0) μ (fun j => s j - t j) move i x := by
  simp only [transferredWeights, mul_sub, sub_mul, sum_sub_distrib]
  ring

omit [Fintype G] in
theorem transferred_column_lipschitz (base : I → G → ℝ) (μ s t : I → ℝ)
    (move : I → I → G → ℝ) (a : I → G) (y : G) {C : ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hTotal : ∑ i, μ i = 1)
    (hMove : ∀ i j, |move i j (y - a j) - move i j (y - a i)| ≤ C) :
    |(∑ i, transferredWeights base μ s move i (y - a i)) -
      (∑ i, transferredWeights base μ t move i (y - a i))| ≤ C * ∑ j, |s j - t j| := by
  rw [← sum_sub_distrib]
  simp_rw [transferred_sub]
  simpa only [sum_const_zero, sub_zero] using
    transferred_column_bound (fun _ _ => 0) μ (fun j => s j - t j) move a y hμ hTotal hMove

omit [AddCommGroup G] [Fintype G] in
theorem transferred_zero (base : I → G → ℝ) (μ s : I → ℝ) (move : I → I → G → ℝ) (i : I) (x : G)
    (hBase : base i x = 0) (hMask : ∀ j, move i j x = 0 ∧ move j i x = 0) :
    transferredWeights base μ s move i x = 0 := by
  simp [transferredWeights, hBase, fun j => (hMask j).1, fun j => (hMask j).2]

omit [AddCommGroup G] [Fintype G] in
/-- The outgoing transfer leaves a prescribed reserve on each path edge. -/
theorem transferred_entry_lower (base : I → G → ℝ) (μ s : I → ℝ) (move : I → I → G → ℝ)
    (i : I) (x : G) {L ε margin : ℝ} (hL : 0 ≤ L) (hμ : ∀ j, 0 ≤ μ j) (hs : ∀ j, 0 ≤ s j)
    (hMass : 1 / 2 ≤ ∑ j, s j) (hMargin : margin ≤ 1 - (1 + ε) * (∑ j, s j))
    (hBase : μ i ≤ base i x) (hGain : ∀ j, 0 ≤ move j i x)
    (hCap : ∀ j, μ i * move i j x ≤ μ i * (1 + ε) - 2 * L) :
    margin * μ i + L ≤ transferredWeights base μ s move i x := by
  have hOutgoing : (∑ j, μ i * s j * move i j x) ≤ (μ i * (1 + ε) - 2 * L) * ∑ j, s j := by
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    have h := mul_le_mul_of_nonneg_right (hCap j) (hs j)
    simpa only [mul_right_comm (μ i)] using h
  have hIncoming : (0 : ℝ) ≤ ∑ j, μ j * s i * move j i x :=
    sum_nonneg (fun j _ => mul_nonneg (mul_nonneg (hμ j) (hs i)) (hGain j))
  have hRoom := mul_le_mul_of_nonneg_right hMargin (hμ i)
  have hLoad := mul_le_mul_of_nonneg_left hMass (show 0 ≤ 2 * L by positivity)
  unfold transferredWeights
  nlinarith only [hOutgoing, hIncoming, hRoom, hLoad, hBase]

end HarmoniousTrees.Compact
