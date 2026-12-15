module

public import HarmoniousTrees.Compact.PathFlow

@[expose] public section

/-! Correcting row and column excesses by expected signed live-path traversals. -/

namespace HarmoniousTrees.Compact

open Finset CycleTrades WalkCycles DenseExact
open scoped BigOperators

variable {G I R C : Type*} [AddCommGroup G] [DecidableEq G] [Fintype I] [DecidableEq I]
variable [Fintype R] [Fintype C]

def pathStart (row : R → G) (col : C → G) : Sum R C → Sum G G
  | .inl x => .inl (row x)
  | .inr y => .inr (col y)

/-- Rows and columns can have different sets of live vertices. Only paths
from live starts are required. -/
structure MarginPathFamily (shift : I → G) (row : R → G) (col : C → G)
    (Sample : Sum R C → Type*) [∀ z, Fintype (Sample z)] where
  law : ∀ z, FiniteLaw (Sample z)
  path : ∀ z, Sample z → List (Edge I G)
  finish : ∀ z, Sample z → Sum G G
  traces : ∀ z p, Traces Edge.source Edge.target (path z p) (pathStart row col z) (finish z p)
  valid : ∀ z p e, e ∈ path z p → e.valid shift
  rowMass : G → ℝ
  columnMass : G → ℝ
  row_probability : ∀ z x, (law z).probability (fun p => finish z p = .inl x) =
    match z with
    | .inl _ => rowMass x
    | .inr _ => 0
  column_probability : ∀ z y, (law z).probability (fun p => finish z p = .inr y) =
    match z with
    | .inl _ => 0
    | .inr _ => columnMass y

namespace MarginPathFamily

variable {shift : I → G} {row : R → G} {col : C → G}
variable {Sample : Sum R C → Type*} [∀ z, Fintype (Sample z)]

noncomputable def meanContribution (P : MarginPathFamily shift row col Sample) (z : Sum R C) (i : I) (x : G) : ℝ :=
  (P.law z).expect (fun p => pathContribution (P.path z p) i x)

noncomputable def meanLoad (P : MarginPathFamily shift row col Sample) (z : Sum R C) (i : I) (x : G) : ℝ :=
  (P.law z).expect (fun p => pathLoad (P.path z p) i x)

noncomputable def correction (P : MarginPathFamily shift row col Sample)
    (f : R → ℝ) (g : C → ℝ) (i : I) (x : G) : ℝ :=
  -(∑ u, f u * P.meanContribution (.inl u) i x) + ∑ v, g v * P.meanContribution (.inr v) i x

omit [DecidableEq I] in
private theorem sum_expected {Ω : Type*} [Fintype Ω] (law : FiniteLaw Ω) (F : I → Ω → ℝ) :
    (∑ i, law.expect (F i)) = law.expect (fun p => ∑ i, F i p) := by
  simp only [FiniteLaw.expect, mul_sum]
  exact sum_comm

omit [AddCommGroup G] in
private theorem expect_endpoint {Ω : Type*} [Fintype Ω] (law : FiniteLaw Ω) (finish : Ω → Sum G G)
    (z : Sum G G) :
    law.expect (fun p => endpointIndicator (finish p) z) = law.probability (fun p => finish p = z) := by
  unfold FiniteLaw.expect FiniteLaw.probability endpointIndicator
  apply sum_congr rfl
  intro p _
  by_cases h : finish p = z <;> simp [h]

omit [Fintype R] [Fintype C] in
theorem row_meanContribution (P : MarginPathFamily shift row col Sample) (z : Sum R C) (x : G) :
    (∑ i, P.meanContribution z i x) =
      endpointIndicator (pathStart row col z) (.inl x) -
        (match z with | .inl _ => P.rowMass x | .inr _ => 0) := by
  unfold meanContribution
  rw [sum_expected]
  have h p := path_row_contribution (P.path z p) (P.traces z p) x
  simp_rw [h, FiniteLaw.expect_sub, FiniteLaw.expect_const, expect_endpoint, P.row_probability]

omit [Fintype R] [Fintype C] in
theorem column_meanContribution (P : MarginPathFamily shift row col Sample) (z : Sum R C) (y : G) :
    (∑ i, P.meanContribution z i (y - shift i)) =
      (match z with | .inl _ => 0 | .inr _ => P.columnMass y) -
        endpointIndicator (pathStart row col z) (.inr y) := by
  unfold meanContribution
  rw [sum_expected]
  have h p := path_column_contribution shift (P.path z p) (P.traces z p) (P.valid z p) y
  simp_rw [h, FiniteLaw.expect_sub, FiniteLaw.expect_const, expect_endpoint, P.column_probability]

theorem correction_row_sum (P : MarginPathFamily shift row col Sample) {f : R → ℝ}
    (g : C → ℝ) (hf : ∑ u, f u = 0) (hRow : Function.Injective row) (x : R) :
    ∑ i, P.correction f g i (row x) = - f x := by
  classical
  simp only [correction, sum_add_distrib, sum_neg_distrib]
  rw [sum_comm (f := fun i u => f u * P.meanContribution (.inl u) i (row x)),
    sum_comm (f := fun i v => g v * P.meanContribution (.inr v) i (row x))]
  simp only [← mul_sum, P.row_meanContribution, pathStart, endpointIndicator, Sum.inl.injEq,
    reduceCtorEq, ite_false, sub_self, mul_zero, sum_const_zero, add_zero, mul_sub, sum_sub_distrib]
  have hd : ∑ u, f u * (if row u = row x then 1 else 0) = f x := by
    simp [hRow.eq_iff, mul_ite]
  rw [hd, ← sum_mul, hf, zero_mul, sub_zero]

theorem correction_column_sum (P : MarginPathFamily shift row col Sample) (f : R → ℝ) {g : C → ℝ}
    (hg : ∑ v, g v = 0) (hCol : Function.Injective col) (y : C) :
    ∑ i, P.correction f g i (col y - shift i) = - g y := by
  classical
  simp only [correction, sum_add_distrib, sum_neg_distrib]
  rw [sum_comm (f := fun i u => f u * P.meanContribution (.inl u) i (col y - shift i)),
    sum_comm (f := fun i v => g v * P.meanContribution (.inr v) i (col y - shift i))]
  simp only [← mul_sum, P.column_meanContribution, pathStart, endpointIndicator, Sum.inr.injEq,
    reduceCtorEq, ite_false, sub_self, mul_zero, sum_const_zero, neg_zero, zero_add, mul_sub, sum_sub_distrib]
  have hd : ∑ v, g v * (if col v = col y then 1 else 0) = g y := by
    simp [hCol.eq_iff, mul_ite]
  rw [hd, ← sum_mul, hg, zero_mul, zero_sub]

omit [Fintype I] [Fintype R] [Fintype C] in
theorem abs_meanContribution_le (P : MarginPathFamily shift row col Sample) (z : Sum R C) (i : I) (x : G) :
    |P.meanContribution z i x| ≤ P.meanLoad z i x := by
  unfold meanContribution meanLoad FiniteLaw.expect
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro p _
  rw [abs_mul, abs_of_nonneg ((P.law z).nonnegative p)]
  exact mul_le_mul_of_nonneg_left (abs_pathContribution_le (P.path z p) i x) ((P.law z).nonnegative p)

omit [Fintype I] in
theorem abs_correction_le (P : MarginPathFamily shift row col Sample) (f : R → ℝ) (g : C → ℝ)
    (i : I) (x : G) :
    |P.correction f g i x| ≤ (∑ u, |f u| * P.meanLoad (.inl u) i x) + ∑ v, |g v| * P.meanLoad (.inr v) i x := by
  unfold correction
  apply (abs_add_le _ _).trans
  rw [abs_neg]
  apply add_le_add
  · apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro u _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (P.abs_meanContribution_le (.inl u) i x) (abs_nonneg _)
  · apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro v _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (P.abs_meanContribution_le (.inr v) i x) (abs_nonneg _)

theorem correction_sub (P : MarginPathFamily shift row col Sample)
    (f f' : R → ℝ) (g g' : C → ℝ) (i : I) (x : G) :
    P.correction f g i x - P.correction f' g' i x =
      P.correction (fun u => f u - f' u) (fun v => g v - g' v) i x := by
  simp only [correction, sub_mul, sum_sub_distrib]
  ring

theorem correction_bound_with_reserve (P : MarginPathFamily shift row col Sample)
    (f : R → ℝ) (g : C → ℝ) (u : R → ℝ) (v : C → ℝ) {err : ℝ} (i : I) (x : G)
    (hf : ∀ r, |f r| ≤ u r + err) (hg : ∀ c, |g c| ≤ v c + err) :
    |P.correction f g i x| ≤
      ((∑ r, u r * P.meanLoad (.inl r) i x) + ∑ c, v c * P.meanLoad (.inr c) i x) +
        err * ((∑ r : R, P.meanLoad (.inl r) i x) + ∑ c : C, P.meanLoad (.inr c) i x) := by
  have hNonneg (z : Sum R C) : 0 ≤ P.meanLoad z i x :=
    (abs_nonneg _).trans (P.abs_meanContribution_le z i x)
  refine (P.abs_correction_le f g i x).trans ?_
  have h₁ : (∑ r : R, |f r| * P.meanLoad (.inl r) i x) ≤
      ∑ r : R, (u r + err) * P.meanLoad (.inl r) i x :=
    sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hf r) (hNonneg (.inl r))
  have h₂ : (∑ c : C, |g c| * P.meanLoad (.inr c) i x) ≤
      ∑ c : C, (v c + err) * P.meanLoad (.inr c) i x :=
    sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (hg c) (hNonneg (.inr c))
  apply (add_le_add h₁ h₂).trans_eq
  simp only [add_mul, sum_add_distrib, mul_add, mul_sum]
  ring

noncomputable def weightedLoad (P : MarginPathFamily shift row col Sample)
    (u : R → ℝ) (v : C → ℝ) (i : I) (x : G) : ℝ :=
  (∑ r, u r * P.meanLoad (.inl r) i x) + ∑ c, v c * P.meanLoad (.inr c) i x

theorem correction_le_weightedLoad (P : MarginPathFamily shift row col Sample)
    (f : R → ℝ) (g : C → ℝ) (u : R → ℝ) (v : C → ℝ) {err : ℝ} (hErr : 0 ≤ err)
    (H : ℝ) (μ : I → ℝ) (i : I) (x : G)
    (hf : ∀ r, |f r| ≤ u r + err) (hg : ∀ c, |g c| ≤ v c + err)
    (hCapacity : (∑ r : R, P.meanLoad (.inl r) i x) + ∑ c : C, P.meanLoad (.inr c) i x ≤ H * μ i) :
    |P.correction f g i x| ≤ P.weightedLoad u v i x + (err * H) * μ i := by
  refine (P.correction_bound_with_reserve f g u v i x hf hg).trans ?_
  rw [weightedLoad, mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hCapacity hErr)

theorem sum_abs_correction_le_weightedLoad [Fintype G] (P : MarginPathFamily shift row col Sample)
    (f : R → ℝ) (g : C → ℝ) (u : R → ℝ) (v : C → ℝ) {err : ℝ} (hErr : 0 ≤ err)
    (H : ℝ) (μ : I → ℝ) (i : I)
    (hf : ∀ r, |f r| ≤ u r + err) (hg : ∀ c, |g c| ≤ v c + err)
    (hCapacity : ∀ x, (∑ r : R, P.meanLoad (.inl r) i x) + ∑ c : C, P.meanLoad (.inr c) i x ≤ H * μ i) :
    (∑ x, |P.correction f g i x|) ≤ (∑ x, P.weightedLoad u v i x) +
      (Fintype.card G : ℝ) * (err * H) * μ i := by
  refine (sum_le_sum (fun x (_ : x ∈ univ) =>
    P.correction_le_weightedLoad f g u v hErr H μ i x hf hg (hCapacity x))).trans_eq ?_
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_assoc]

end MarginPathFamily

end HarmoniousTrees.Compact
