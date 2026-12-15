module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Degree accounting for the nonleaf core and its many vertices of degree at most two. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem one_degree_controls_branching (d : V → ℕ) (hPos : ∀ v, 1 ≤ d v)
    (hSum : (∑ v, d v)+2 = 2*Fintype.card V) :
    let leaves := (univ : Finset V).filter (fun v => d v=1)
    let branch := (univ : Finset V).filter (fun v => 3 ≤ d v)
    branch.card+2 ≤ leaves.card ∧
    ∀ S : Finset V, (∑ v ∈ S, d v)+2 ≤ 2*S.card+leaves.card := by
  intro leaves branch
  have hDegree (v : V) : d v+(if d v=1 then 1 else 0) = 2+(d v-2) := by
    have := hPos v
    split_ifs <;> omega
  have hExcess : (∑ v, (d v-2))+2 = leaves.card := by
    have h := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => hDegree v)
    rw [sum_add_distrib,sum_add_distrib] at h
    have hLeaf : ∑ v : V, (if d v=1 then (1:ℕ) else 0) = leaves.card := by
      rw [← sum_filter,sum_const]
      change leaves.card*1 = leaves.card
      simp
    rw [hLeaf,sum_const,card_univ] at h
    change (∑ v, d v)+leaves.card = Fintype.card V*2+∑ v, (d v-2) at h
    omega
  constructor
  · have hBranch : branch.card ≤ ∑ v, (d v-2) := by
      calc
        _ = ∑ _v ∈ branch, (1 : ℕ) := by simp
        _ ≤ ∑ v ∈ branch, (d v-2) := sum_le_sum (fun v hv => by have := (mem_filter.mp hv).2; omega)
        _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
    omega
  · intro S
    have h := sum_le_sum (s := S) (fun v _ => show d v ≤ 2+(d v-2) by omega)
    rw [sum_add_distrib,sum_const] at h
    change (∑ v ∈ S, d v) ≤ S.card*2+∑ v ∈ S, (d v-2) at h
    have hSub : (∑ v ∈ S, (d v-2)) ≤ ∑ v, (d v-2) := sum_le_sum_of_subset (subset_univ _)
    omega

theorem exists_light_vertex_of_small_core_degree (degree coreDegree : V → ℕ) (maxSum : ℕ)
    (hPos : ∀ v, 1 ≤ coreDegree v) (hCore : (∑ v, coreDegree v)+2 = 2*Fintype.card V)
    (hDegree : ∑ v, degree v ≤ maxSum) :
    ∃ v, coreDegree v ≤ 2 ∧ degree v*Fintype.card V ≤ 2*maxSum := by
  let low := (univ : Finset V).filter (fun v => coreDegree v ≤ 2)
  let high := (univ : Finset V).filter (fun v => ¬coreDegree v ≤ 2)
  have hPartition : low.card+high.card=Fintype.card V := by
    simpa only [card_univ] using card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => coreDegree v ≤ 2)
  have hHigh : high.card+high.card ≤ Fintype.card V-2 := by
    have h := sum_le_sum (s := (univ : Finset V)) (fun v _ =>
      show 1+(if v ∈ high then 2 else 0) ≤ coreDegree v by
        by_cases hv : v ∈ high
        · have := (mem_filter.mp hv).2
          simp [hv]
          omega
        · simp [hv,hPos v])
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ] at h
    have hSet : (univ : Finset V).filter (fun v => v∈high) = high := by ext v; simp
    rw [hSet] at h
    change Fintype.card V*1+high.card*2 ≤ ∑ v, coreDegree v at h
    omega
  have hLow : Fintype.card V ≤ 2*low.card := by omega
  have hNE : low.Nonempty := card_pos.mp (by omega)
  obtain ⟨v,hv,hMin⟩ := low.exists_min_image degree hNE
  have hAvg : low.card*degree v ≤ maxSum := calc
    _ = ∑ _w ∈ low, degree v := by simp
    _ ≤ ∑ w ∈ low, degree w := sum_le_sum (fun w hw => hMin w hw)
    _ ≤ ∑ w, degree w := sum_le_sum_of_subset (subset_univ _)
    _ ≤ _ := hDegree
  refine ⟨v,(mem_filter.mp hv).2,?_⟩
  calc
    _ ≤ degree v*(2*low.card) := Nat.mul_le_mul_left _ hLow
    _ = 2*(low.card*degree v) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 hAvg

end HarmoniousTrees.CompactDense
