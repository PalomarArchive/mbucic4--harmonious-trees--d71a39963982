module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

/-! The exceptional six-edge path and the sum correction on its chosen phases. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

variable {G I : Type*} [AddCommGroup G] [DecidableEq I] [Fintype I]

/-- Correct the sum by changing one phase by an element in the kernel of doubling. -/
theorem adjust_doubled_phases [Nonempty I] (γ η e : I → G) (step σ : G)
    (hDouble : ∀ i, 2 • e i = η i-γ i-3 • step)
    (hSum : 2 • σ = ∑ i, (γ i+η i-step)) :
    ∃ e' : I → G, (∀ i, 2 • e' i = η i-γ i-3 • step) ∧
      (∑ i, (γ i+e' i+step)) = σ := by
  classical
  let old := ∑ i, (γ i+e i+step)
  let δ := σ-old
  have hOld : 2 • old = ∑ i, (γ i+η i-step) := by
    rw [show old = _ from rfl, Finset.smul_sum]
    apply sum_congr rfl
    intro i _
    rw [smul_add, smul_add, hDouble]
    abel
  have hδ : 2 • δ = 0 := by rw [show δ = σ-old from rfl, smul_sub, hOld, hSum, sub_self]
  let j : I := Classical.choice inferInstance
  let e' := Function.update e j (e j+δ)
  have hPt (i : I) : e' i = e i + (if i=j then δ else 0) := by
    by_cases h : i=j
    · subst i
      simp [e']
    · simp [e',h,Function.update_of_ne]
  refine ⟨e', fun i => ?_, ?_⟩
  · simp only [hPt, smul_add, smul_ite, smul_zero, hδ, ite_self, add_zero, hDouble]
  · have hReorder (i : I) (v : G) : γ i+(e i+v)+step = (γ i+e i+step)+v := by abel
    simp_rw [hPt,hReorder]
    rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _)]
    change old+δ = σ
    dsimp [δ]
    abel

def exceptionalPathLabels (x γ t e step : G) : Fin 7 → G :=
  let u := γ-x
  ![x,u,t-u,u+e,t+step-u-e,u+2 • e,x+3 • step]

def exceptionalPathColors (γ η t e step : G) : Fin 6 → G :=
  ![γ,t,t+e,t+step,t+e+step,η]

/-- The six prescribed colors are exactly the edge sums of the exceptional path. -/
theorem exceptionalPath_edge_sum (x γ η t e step : G)
    (hDouble : 2 • e = η-γ-3 • step) (i : Fin 6) :
    exceptionalPathLabels x γ t e step i.castSucc + exceptionalPathLabels x γ t e step i.succ =
      exceptionalPathColors γ η t e step i := by
  fin_cases i
  · change x+(γ-x)=γ
    abel
  · change (γ-x)+(t-(γ-x))=t
    abel
  · change (t-(γ-x))+((γ-x)+e)=t+e
    abel
  · change ((γ-x)+e)+(t+step-(γ-x)-e)=t+step
    abel
  · change (t+step-(γ-x)-e)+((γ-x)+2 • e)=t+e+step
    abel
  · change ((γ-x)+2 • e)+(x+3 • step)=η
    rw [hDouble]
    abel

end HarmoniousTrees.CompactDense
