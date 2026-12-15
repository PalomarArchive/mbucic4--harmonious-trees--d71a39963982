module

public import HarmoniousTrees.DenseMatching
public import Mathlib.Tactic

@[expose] public section

/-! The exact matching fills the three free slots of each ordinary six-edge path. -/

namespace HarmoniousTrees.CompactDense

open DenseExact

variable {I G : Type*} [AddCommGroup G]

def ordinaryPathLabels (x step : G) (y : Fin 3 → G) : Fin 7 → G :=
  ![x,y 0,x+step,y 1,x+2 • step,y 2,x+3 • step]

def ordinaryPathColors (step : G) (z : Fin 3 → G) : Fin 6 → G :=
  ![z 0,z 0+step,z 1,z 1+step,z 2,z 2+step]

theorem ordinaryPath_edge_sum (x step : G) (y z : Fin 3 → G)
    (h : ∀ j : Fin 3, x + j.val • step + y j = z j) (i : Fin 6) :
    ordinaryPathLabels x step y i.castSucc + ordinaryPathLabels x step y i.succ =
      ordinaryPathColors step z i := by
  have h₀ : x+y 0 = z 0 := by simpa using h 0
  have h₁ : x+step+y 1 = z 1 := by simpa using h 1
  have h₂ : x+2 • step+y 2 = z 2 := h 2
  fin_cases i
  · exact h₀
  · change y 0+(x+step)=z 0+step
    rw [← h₀]
    abel
  · exact h₁
  · change y 1+(x+2 • step)=z 1+step
    rw [← h₁]
    abel
  · exact h₂
  · change y 2+(x+3 • step)=z 2+step
    rw [← h₂]
    abel

theorem ordinary_path_slots_of_matching (parts : Triple G) (start : I → G) (step : G)
    (slots : I × Fin 3 ≃ parts 0)
    (hSlots : ∀ x : I × Fin 3, (slots x : G) = start x.1+x.2.val • step)
    (hMatching : PerfectSumMatching parts) :
    ∃ (labels : I × Fin 3 ≃ parts 1) (colors : I × Fin 3 ≃ parts 2),
      ∀ x : I, ∀ i : Fin 6,
        ordinaryPathLabels (start x) step (fun j => labels (x,j)) i.castSucc +
          ordinaryPathLabels (start x) step (fun j => labels (x,j)) i.succ =
        ordinaryPathColors step (fun j => colors (x,j)) i := by
  obtain ⟨m₁,m₂,h⟩ := hMatching
  refine ⟨slots.trans m₁,slots.trans m₂,fun x i => ordinaryPath_edge_sum _ _ _ _ ?_ i⟩
  intro j
  simpa only [← hSlots (x,j),Equiv.trans_apply] using h (slots (x,j))

end HarmoniousTrees.CompactDense
