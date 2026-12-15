module

public import HarmoniousTrees.FiniteExpectations

@[expose] public section

/-! Weighted tripartite hypergraphs for the compact manuscript's greedy matching proof. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.WeightedGreedy

abbrev Vertex (V : Type*) := Fin 3 × V
abbrev Edge (V : Type*) := Fin 3 → V

structure State (V : Type*) where
  parts : Fin 3 → Finset V
  weight : Edge V → ℝ
  weight_nonneg : ∀ e, 0 ≤ weight e
  support : ∀ e, 0 < weight e → ∀ i, e i ∈ parts i

def endpoint {V : Type*} (e : Edge V) (i : Fin 3) : Vertex V := (i, e i)

section

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable section

def State.vertices (A : State V) : Finset (Vertex V) := univ.filter (fun x => x.2 ∈ A.parts x.1)

@[simp] theorem State.mem_vertices (A : State V) (x : Vertex V) :
    x ∈ A.vertices ↔ x.2 ∈ A.parts x.1 := by simp [State.vertices]

def State.total (A : State V) : ℝ := ∑ e, A.weight e

def State.degree (A : State V) (x : Vertex V) : ℝ := ∑ e, if e x.1 = x.2 then A.weight e else 0

def State.codegree (A : State V) (x y : Vertex V) : ℝ :=
  ∑ e, if e x.1 = x.2 ∧ e y.1 = y.2 then A.weight e else 0

def State.error (A : State V) (d : ℝ) : ℝ := ∑ x ∈ A.vertices, (A.degree x - d)^2

theorem State.degree_nonneg (A : State V) (x : Vertex V) : 0 ≤ A.degree x :=
  sum_nonneg (fun e _ => by split_ifs <;> simp [A.weight_nonneg e])

theorem State.codegree_nonneg (A : State V) (x y : Vertex V) : 0 ≤ A.codegree x y :=
  sum_nonneg (fun e _ => by split_ifs <;> simp [A.weight_nonneg e])

theorem State.weight_le_degree (A : State V) (e : Edge V) (i : Fin 3) :
    A.weight e ≤ A.degree (endpoint e i) := by
  change A.weight e ≤ ∑ f : Edge V, if f i = e i then A.weight f else 0
  have h := single_le_sum
    (f := fun f : Edge V => if f i = e i then A.weight f else 0)
    (fun f _ => by split_ifs <;> simp [A.weight_nonneg]) (mem_univ e)
  rw [ite_eq_left rfl] at h
  exact h

theorem State.vertices_card (A : State V) : A.vertices.card = ∑ i, (A.parts i).card := by
  rw [Finset.card_eq_sum_ones, State.vertices, sum_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  simp

theorem State.sum_over_endpoints (A : State V) (e : Edge V) (he : ∀ i, e i ∈ A.parts i)
    (f : Vertex V → ℝ) :
    (∑ x ∈ A.vertices, if e x.1 = x.2 then f x else 0) = ∑ i, f (endpoint e i) := by
  rw [State.vertices, sum_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  change (∑ y : V, if y ∈ A.parts i then (if e i = y then f (i,y) else 0) else 0) = f (i,e i)
  have h (y : V) : (if y ∈ A.parts i then (if e i = y then f (i,y) else 0) else 0) =
      (if e i = y then f (i,y) else 0) := by
    by_cases hy : e i = y
    · simp [← hy, he i]
    · simp [hy]
  simp_rw [h]
  simp only [sum_ite_eq, mem_univ, ite_true]

/-- The degree-biased law of one endpoint of a weighted random edge. -/
theorem State.sum_degree_mul (A : State V) (f : Vertex V → ℝ) :
    (∑ x ∈ A.vertices, A.degree x * f x) = ∑ e, A.weight e * ∑ i, f (endpoint e i) := by
  simp_rw [State.degree, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases h : 0 < A.weight e
  · rw [mul_sum]
    calc
      _ = A.weight e * ∑ x ∈ A.vertices, if e x.1 = x.2 then f x else 0 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro x _
        split_ifs <;> simp
      _ = _ := by rw [A.sum_over_endpoints e (A.support e h), mul_sum]
  · have hZero := le_antisymm (le_of_not_gt h) (A.weight_nonneg e)
    simp [hZero]

theorem State.sum_degree (A : State V) :
    (∑ x ∈ A.vertices, A.degree x) = 3 * A.total := by
  have h := A.sum_degree_mul (fun _ => 1)
  simp only [mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
  rw [State.total, mul_sum]
  simpa [mul_comm] using h

def State.erase (A : State V) (e : Edge V) : State V where
  parts i := (A.parts i).erase (e i)
  weight f := if ∀ i, f i ≠ e i then A.weight f else 0
  weight_nonneg f := by split_ifs <;> simp [A.weight_nonneg]
  support f hf i := by
    split_ifs at hf with h
    · exact mem_erase.2 ⟨h i, A.support f hf i⟩
    · exact (lt_irrefl 0 hf).elim

theorem State.erase_vertices_subset (A : State V) (e : Edge V) : (A.erase e).vertices ⊆ A.vertices :=
  fun x hx => (A.mem_vertices x).2 (mem_of_mem_erase (((A.erase e).mem_vertices x).1 hx))

omit [Fintype V] in
theorem State.erase_weight_le (A : State V) (e f : Edge V) : (A.erase e).weight f ≤ A.weight f := by
  change (if ∀ i, f i ≠ e i then A.weight f else 0) ≤ A.weight f
  split_ifs <;> simp [A.weight_nonneg]

theorem State.erase_codegree_le (A : State V) (e : Edge V) (x y : Vertex V) :
    (A.erase e).codegree x y ≤ A.codegree x y :=
  sum_le_sum (fun f _ => by split_ifs <;> simp [A.erase_weight_le])

private theorem other_positions (i j : Fin 3) : j ≠ i ↔ j = i+1 ∨ j = i+2 := by
  fin_cases i <;> fin_cases j <;> decide

/-- Edges through `x` lost after erasing `e`, counted only when hit away from `x`. -/
def State.loss (A : State V) (e : Edge V) (x : Vertex V) : ℝ :=
  ∑ f, if f x.1 = x.2 ∧ (f (x.1+1) = e (x.1+1) ∨ f (x.1+2) = e (x.1+2)) then A.weight f else 0

def State.doubleHit (A : State V) (e : Edge V) (x : Vertex V) : ℝ :=
  ∑ f, if f x.1 = x.2 ∧ f (x.1+1) = e (x.1+1) ∧ f (x.1+2) = e (x.1+2) then A.weight f else 0

theorem State.loss_formula (A : State V) (e : Edge V) (x : Vertex V) :
    A.loss e x = A.codegree x (endpoint e (x.1+1)) + A.codegree x (endpoint e (x.1+2)) - A.doubleHit e x := by
  simp only [State.loss, State.codegree, State.doubleHit, ← sum_add_distrib, ← sum_sub_distrib, endpoint]
  apply sum_congr rfl
  intro f _
  by_cases h0 : f x.1 = x.2 <;> by_cases h1 : f (x.1+1) = e (x.1+1) <;>
    by_cases h2 : f (x.1+2) = e (x.1+2) <;> simp [h0,h1,h2]

theorem State.loss_nonneg (A : State V) (e : Edge V) (x : Vertex V) : 0 ≤ A.loss e x :=
  sum_nonneg (fun f _ => by split_ifs <;> simp [A.weight_nonneg])

theorem State.loss_le (A : State V) (e : Edge V) (x : Vertex V) {r : ℝ}
    (hCodegree : ∀ x y : Vertex V, x.1 ≠ y.1 → A.codegree x y ≤ r) : A.loss e x ≤ 2*r := by
  have hDouble : 0 ≤ A.doubleHit e x := sum_nonneg (fun f _ => by split_ifs <;> simp [A.weight_nonneg])
  have hNext := hCodegree x (endpoint e (x.1+1)) (by have := (other_positions x.1 (x.1+1)).2 (Or.inl rfl); exact this.symm)
  have hPrev := hCodegree x (endpoint e (x.1+2)) (by have := (other_positions x.1 (x.1+2)).2 (Or.inr rfl); exact this.symm)
  rw [A.loss_formula]
  linarith

theorem State.erase_degree (A : State V) (e : Edge V) {x : Vertex V}
    (hx : x ∈ (A.erase e).vertices) : (A.erase e).degree x = A.degree x - A.loss e x := by
  have hNe : x.2 ≠ e x.1 := (mem_erase.1 (((A.erase e).mem_vertices x).1 hx)).1
  simp only [State.degree, State.loss, ← sum_sub_distrib]
  apply sum_congr rfl
  intro f _
  by_cases hAt : f x.1 = x.2
  · have hNoHit : (∀ j, f j ≠ e j) ↔ f (x.1+1) ≠ e (x.1+1) ∧ f (x.1+2) ≠ e (x.1+2) := by
      refine ⟨fun h => ⟨h _, h _⟩, fun h j => ?_⟩
      by_cases hj : j = x.1
      · rw [hj, hAt]
        exact hNe
      · rcases (other_positions _ _).1 hj with hj | hj
        · simpa only [hj] using h.1
        · simpa only [hj] using h.2
    by_cases h1 : f (x.1+1) = e (x.1+1) <;> by_cases h2 : f (x.1+2) = e (x.1+2) <;>
      simp [State.erase, hAt, hNoHit, h1, h2]
  · simp [hAt]

omit [Fintype V] in
theorem State.erase_parts_card (A : State V) (e : Edge V) (he : 0 < A.weight e)
    (i : Fin 3) : ((A.erase e).parts i).card = (A.parts i).card - 1 :=
  card_erase_of_mem (A.support e he i)

end

end

end HarmoniousTrees.WeightedGreedy
