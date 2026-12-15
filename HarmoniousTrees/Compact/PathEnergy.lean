module

public import HarmoniousTrees.Compact.MarginFlow
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-! Bounding the discrepancy between path endpoints by its edge energy. -/

namespace HarmoniousTrees.Compact

open Finset CycleTrades WalkCycles
open scoped BigOperators

variable {G I : Type*}

def edgeDifference (value : Sum G G → ℝ) (e : Edge I G) : ℝ :=
  value e.source - value e.target

theorem trace_telescope (value : Sum G G → ℝ) (path : List (Edge I G)) {start finish : Sum G G}
    (hTrace : Traces Edge.source Edge.target path start finish) :
    (path.map (edgeDifference value)).sum = value start - value finish := by
  induction path generalizing start with
  | nil =>
    change start = finish at hTrace
    simp [hTrace]
  | cons e tail ih =>
    change start = e.source ∧ Traces Edge.source Edge.target tail e.target finish at hTrace
    simp only [List.map_cons, List.sum_cons, edgeDifference]
    rw [ih hTrace.2, hTrace.1]
    ring

def pathEnergy (value : Sum G G → ℝ) (path : List (Edge I G)) : ℝ :=
  (path.map (fun e => (edgeDifference value e) ^ 2)).sum

theorem pathEnergy_nonneg (value : Sum G G → ℝ) (path : List (Edge I G)) : 0 ≤ pathEnergy value path := by
  induction path with
  | nil => exact le_rfl
  | cons e tail ih => exact add_nonneg (sq_nonneg _) ih

theorem trace_energy_bound (value : Sum G G → ℝ) (path : List (Edge I G)) {start finish : Sum G G}
    (hTrace : Traces Edge.source Edge.target path start finish) {L : ℕ} (hLength : path.length ≤ L) :
    (value start - value finish) ^ 2 ≤ (L : ℝ) * pathEnergy value path := by
  rw [← trace_telescope value path hTrace]
  have h := (↑(path.map (edgeDifference value)) : Multiset ℝ).sq_sum_le_card_mul_sum_sq
  have h' : (path.map (edgeDifference value)).sum ^ 2 ≤ (path.length : ℝ) * pathEnergy value path := by
    simpa only [Multiset.sum_coe, Multiset.map_coe, Multiset.coe_card, List.length_map, List.map_map,
      Function.comp_def, pathEnergy] using h
  exact h'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hLength) (pathEnergy_nonneg _ _))

section ShiftEnergy

variable [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]

def cellEnergy (shift : I → G) (value : Sum G G → ℝ) (i : I) (x : G) : ℝ :=
  (value (.inl x) - value (.inr (x + shift i))) ^ 2

private def cellOf : Edge I G → I × G
  | .positive i x _ | .negative i x _ => (i, x)

omit [AddCommGroup G] [Fintype G] [Fintype I] in
private theorem abs_edgeContribution (e : Edge I G) (i : I) (x : G) :
    |edgeContribution i x e| = if cellOf e = (i, x) then 1 else 0 := by
  cases e <;> simp only [edgeContribution, cellOf, Prod.mk.injEq, abs_ite, abs_neg, abs_one, abs_zero]

private theorem edgeEnergy_sum_load (shift : I → G) (value : Sum G G → ℝ)
    (e : Edge I G) (he : e.valid shift) :
    (edgeDifference value e) ^ 2 = ∑ i, ∑ x, |edgeContribution i x e| * cellEnergy shift value i x := by
  let c := cellOf e
  let F (i : I) (x : G) := |edgeContribution i x e| * cellEnergy shift value i x
  have hOff (i : I) (x : G) (hn : c ≠ (i, x)) : F i x = 0 := by
    unfold F
    rw [abs_edgeContribution, ite_eq_right hn, zero_mul]
  have hRows : (∑ i, ∑ x, F i x) = ∑ x, F c.1 x := by
    apply sum_eq_single c.1
    · intro i _ hi
      exact sum_eq_zero (fun x _ => hOff i x (fun h => hi (congrArg Prod.fst h).symm))
    · simp
  have hRow : (∑ x, F c.1 x) = F c.1 c.2 := by
    apply sum_eq_single c.2
    · intro x _ hx
      exact hOff c.1 x (fun h => hx (congrArg Prod.snd h).symm)
    · simp
  change (edgeDifference value e) ^ 2 = ∑ i, ∑ x, F i x
  rw [hRows, hRow]
  unfold F
  rw [abs_edgeContribution, ite_eq_left (show cellOf e = (c.1, c.2) from rfl), one_mul]
  cases e with
  | positive j x y =>
    have h : x + shift j = y := he
    simp [edgeDifference, Edge.source, Edge.target, cellEnergy, c, cellOf, h]
  | negative j x y =>
    have h : x + shift j = y := he
    simp only [edgeDifference, Edge.source, Edge.target, cellEnergy, c, cellOf, h]
    ring

/-- Expected load counts every traversal, so the energy can be summed by
cells even on paths that revisit vertices or edges. -/
theorem pathEnergy_sum_load (shift : I → G) (value : Sum G G → ℝ) (path : List (Edge I G))
    (hLegal : ∀ e ∈ path, e.valid shift) :
    pathEnergy value path = ∑ i, ∑ x, pathLoad path i x * cellEnergy shift value i x := by
  induction path with
  | nil => simp [pathEnergy, pathLoad]
  | cons e tail ih =>
    change (edgeDifference value e) ^ 2 + pathEnergy value tail =
      ∑ i, ∑ x, (|edgeContribution i x e| + pathLoad tail i x) * cellEnergy shift value i x
    rw [edgeEnergy_sum_load shift value e (hLegal e (List.mem_cons_self ..)),
      ih (fun f hf => hLegal f (List.mem_cons_of_mem _ hf))]
    simp only [add_mul, sum_add_distrib]

end ShiftEnergy

section ExpectedEnergy

open DenseExact

variable [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
variable {R C : Type*} [Fintype R] {shift : I → G} {row : R → G} {col : C → G}
variable {Sample : Sum R C → Type*} [∀ z, Fintype (Sample z)]

private theorem expected_value_by_atoms {Ω V : Type*} [Fintype Ω] [Fintype V]
    (law : FiniteLaw Ω) (finish : Ω → V) (value : V → ℝ) :
    law.expect (fun p => value (finish p)) = ∑ x, law.probability (fun p => finish p = x) * value x := by
  change law.expect (value ∘ finish) = _
  rw [← law.expect_map finish value]
  unfold FiniteLaw.expect
  simp only [← FiniteLaw.probability_atom (law.map finish), FiniteLaw.probability_map]

omit [Fintype R] in
theorem MarginPathFamily.expected_path_energy (P : MarginPathFamily shift row col Sample)
    (value : Sum G G → ℝ) (z : Sum R C) :
    (P.law z).expect (fun p => pathEnergy value (P.path z p)) =
      ∑ i, ∑ x, P.meanLoad z i x * cellEnergy shift value i x := by
  have hPath (p : Sample z) := pathEnergy_sum_load shift value (P.path z p) (P.valid z p)
  simp_rw [hPath, FiniteLaw.expect, mul_sum]
  rw [sum_comm (f := fun p i => ∑ x, (P.law z).weight p * (pathLoad (P.path z p) i x * cellEnergy shift value i x))]
  apply sum_congr rfl
  intro i _
  simp only [← mul_assoc, MarginPathFamily.meanLoad, FiniteLaw.expect, sum_mul]
  exact sum_comm

omit [Fintype I] [DecidableEq I] in
theorem MarginPathFamily.expected_row_gap (P : MarginPathFamily shift row col Sample)
    (value : Sum G G → ℝ) (r : R)
    (hUniform : ∀ x, P.rowMass x = (∑ s : R, if row s = x then 1 else 0) / (Fintype.card R : ℝ)) :
    (P.law (.inl r)).expect (fun p => (value (.inl (row r)) - value (P.finish (.inl r) p)) ^ 2) =
      (∑ s : R, (value (.inl (row r)) - value (.inl (row s))) ^ 2) / (Fintype.card R : ℝ) := by
  classical
  rw [expected_value_by_atoms (P.law (.inl r)) (P.finish (.inl r))
    (fun z => (value (.inl (row r)) - value z) ^ 2)]
  simp only [Fintype.sum_sum_type, P.row_probability, P.column_probability, zero_mul, sum_const_zero, add_zero]
  simp_rw [hUniform, div_mul_eq_mul_div, ← sum_div, sum_mul]
  apply congrArg (fun z : ℝ => z / (Fintype.card R : ℝ))
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  simp [ite_mul]

/-- Averaging the energies of all row paths charges congestion only to the
cells that the paths traverse. -/
theorem MarginPathFamily.row_pair_energy_bound_of_capacity (P : MarginPathFamily shift row col Sample)
    (value : Sum G G → ℝ) (capacity : I → G → ℝ) {L : ℕ}
    (hLength : ∀ r p, (P.path (.inl r) p).length ≤ L)
    (hLoad : ∀ i x, (∑ r : R, P.meanLoad (.inl r) i x) ≤ capacity i x)
    (hUniform : ∀ x, P.rowMass x = (∑ s : R, if row s = x then 1 else 0) / (Fintype.card R : ℝ)) :
    (∑ r : R, (∑ s : R, (value (.inl (row r)) - value (.inl (row s))) ^ 2) / (Fintype.card R : ℝ)) ≤
      (L : ℝ) * ∑ i, ∑ x, capacity i x * cellEnergy shift value i x := by
  have hPoint (r : R) :
      (∑ s : R, (value (.inl (row r)) - value (.inl (row s))) ^ 2) / (Fintype.card R : ℝ) ≤
        (L : ℝ) * ∑ i, ∑ x, P.meanLoad (.inl r) i x * cellEnergy shift value i x := by
    rw [← P.expected_row_gap value r hUniform, ← P.expected_path_energy value (.inl r),
      ← FiniteLaw.expect_mul_left]
    exact (P.law (.inl r)).expect_le (fun p => trace_energy_bound value _ (P.traces (.inl r) p) (hLength r p))
  calc
    _ ≤ ∑ r : R, (L : ℝ) * ∑ i, ∑ x, P.meanLoad (.inl r) i x * cellEnergy shift value i x :=
      sum_le_sum (fun r _ => hPoint r)
    _ = (L : ℝ) * ∑ i, ∑ x, (∑ r : R, P.meanLoad (.inl r) i x) * cellEnergy shift value i x := by
      rw [← mul_sum]
      congr 1
      simp only [sum_mul]
      rw [sum_comm]
      exact sum_congr rfl (fun i _ => sum_comm)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum (fun i _ => sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (hLoad i x) (sq_nonneg _)))

theorem MarginPathFamily.row_pair_energy_bound (P : MarginPathFamily shift row col Sample)
    (value : Sum G G → ℝ) (μ : I → ℝ) {L : ℕ} {H : ℝ}
    (hLength : ∀ r p, (P.path (.inl r) p).length ≤ L)
    (hLoad : ∀ i x, (∑ r : R, P.meanLoad (.inl r) i x) ≤ H * μ i)
    (hUniform : ∀ x, P.rowMass x = (∑ s : R, if row s = x then 1 else 0) / (Fintype.card R : ℝ)) :
    (∑ r : R, (∑ s : R, (value (.inl (row r)) - value (.inl (row s))) ^ 2) / (Fintype.card R : ℝ)) ≤
      (L : ℝ) * H * ∑ i, ∑ x, μ i * cellEnergy shift value i x := by
  simpa only [mul_sum, mul_assoc] using
    P.row_pair_energy_bound_of_capacity value (fun i _ => H * μ i) hLength hLoad hUniform

end ExpectedEnergy

end HarmoniousTrees.Compact
