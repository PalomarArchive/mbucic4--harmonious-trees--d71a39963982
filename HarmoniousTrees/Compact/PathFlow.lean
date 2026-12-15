module

public import HarmoniousTrees.CycleTrades
public import HarmoniousTrees.FiniteExpectations

@[expose] public section

/-! A signed traversal changes the margins only at the two endpoints. -/

namespace HarmoniousTrees.Compact

open Finset CycleTrades WalkCycles DenseExact
open scoped BigOperators

variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype I] [DecidableEq I]

def edgeContribution (i : I) (x : G) : Edge I G → ℝ
  | .positive j y _ => if j = i ∧ y = x then 1 else 0
  | .negative j y _ => if j = i ∧ y = x then -1 else 0

def pathContribution (path : List (Edge I G)) (i : I) (x : G) : ℝ :=
  (path.map (edgeContribution i x)).sum

def pathLoad (path : List (Edge I G)) (i : I) (x : G) : ℝ :=
  (path.map (fun e => |edgeContribution i x e|)).sum

omit [AddCommGroup G] [Fintype I] in
theorem abs_pathContribution_le (path : List (Edge I G)) (i : I) (x : G) :
    |pathContribution path i x| ≤ pathLoad path i x := by
  induction path with
  | nil => simp [pathContribution, pathLoad]
  | cons e tail ih =>
    change |edgeContribution i x e + pathContribution tail i x| ≤
      |edgeContribution i x e| + pathLoad tail i x
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

def endpointIndicator (x y : Sum G G) : ℝ := if x = y then 1 else 0

omit [AddCommGroup G] in
private theorem row_edge_sum (e : Edge I G) (x : G) :
    ∑ i, edgeContribution i x e = endpointIndicator e.source (.inl x) - endpointIndicator e.target (.inl x) := by
  cases e with
  | positive j y z =>
    by_cases h : y = x <;> simp [edgeContribution, Edge.source, Edge.target, endpointIndicator, h, sum_ite_eq]
  | negative j y z =>
    by_cases h : y = x <;> simp [edgeContribution, Edge.source, Edge.target, endpointIndicator, h, sum_ite_eq]

private theorem column_edge_sum (a : I → G) (e : Edge I G) (he : e.valid a) (y : G) :
    ∑ i, edgeContribution i (y - a i) e = endpointIndicator e.target (.inr y) - endpointIndicator e.source (.inr y) := by
  have hTest (j : I) (x z : G) (hz : x + a j = z) (i : I) :
      (j = i ∧ x = y - a i) ↔ (j = i ∧ z = y) := by
    by_cases hji : j = i
    · subst i
      simp only [true_and]
      exact ⟨fun h => hz.symm.trans (by rw [h, sub_add_cancel]), fun h => eq_sub_of_add_eq (hz.trans h)⟩
    · simp [hji]
  cases e with
  | positive j x z =>
    have hz : x + a j = z := he
    by_cases h : z = y <;>
      simp [edgeContribution, Edge.source, Edge.target, endpointIndicator, hTest j x z hz, h]
  | negative j x z =>
    have hz : x + a j = z := he
    by_cases h : z = y <;>
      simp [edgeContribution, Edge.source, Edge.target, endpointIndicator, hTest j x z hz, h]

omit [AddCommGroup G] in
/-- Repeated traversals of the same cell are counted with multiplicity. -/
theorem path_row_contribution (path : List (Edge I G)) {start finish : Sum G G}
    (hTrace : Traces Edge.source Edge.target path start finish) (x : G) :
    ∑ i, pathContribution path i x =
      endpointIndicator start (.inl x) - endpointIndicator finish (.inl x) := by
  induction path generalizing start with
  | nil =>
    change start = finish at hTrace
    simp [pathContribution, hTrace]
  | cons e tail ih =>
    change start = e.source ∧ Traces Edge.source Edge.target tail e.target finish at hTrace
    change (∑ i, (edgeContribution i x e + pathContribution tail i x)) = _
    rw [sum_add_distrib, row_edge_sum, ih hTrace.2, hTrace.1]
    ring

theorem path_column_contribution (a : I → G) (path : List (Edge I G)) {start finish : Sum G G}
    (hTrace : Traces Edge.source Edge.target path start finish) (hLegal : ∀ e ∈ path, e.valid a) (y : G) :
    ∑ i, pathContribution path i (y - a i) =
      endpointIndicator finish (.inr y) - endpointIndicator start (.inr y) := by
  induction path generalizing start with
  | nil =>
    change start = finish at hTrace
    simp [pathContribution, hTrace]
  | cons e tail ih =>
    change start = e.source ∧ Traces Edge.source Edge.target tail e.target finish at hTrace
    change (∑ i, (edgeContribution i (y - a i) e + pathContribution tail i (y - a i))) = _
    rw [sum_add_distrib, column_edge_sum a e (hLegal e (List.mem_cons_self ..)),
      ih hTrace.2 (fun f hf => hLegal f (List.mem_cons_of_mem _ hf)), hTrace.1]
    ring

end HarmoniousTrees.Compact
