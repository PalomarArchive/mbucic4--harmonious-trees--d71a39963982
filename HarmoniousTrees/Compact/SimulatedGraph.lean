module

public import HarmoniousTrees.Compact.SimulatedChild

@[expose] public section

/-! The simulated zero child uses the actual incoming edges of eight
sibling branches. -/

namespace HarmoniousTrees.Compact

variable {V : Type*}

structure SimulatedPlace (parent : V → V) (site : V) where
  children : Fin 8 → V
  below : Fin 8 → V
  child_parent : ∀ i, parent (children i) = site
  below_parent : ∀ i, parent (below i) = children i
  children_injective : Function.Injective children
  disjoint : ∀ i j, children i ≠ below j

namespace SimulatedPlace

variable {parent : V → V} {site : V}

def preliminary (place : SimulatedPlace parent site) : Fin 11 → V :=
  ![place.children 0,place.children 1,place.children 2,place.children 3,place.children 4,
    place.children 5,place.children 6,place.below 2,place.below 3,place.below 4,place.below 0]

def free (place : SimulatedPlace parent site) : Fin 3 → V :=
  ![place.children 7,place.below 1,place.below 6]

theorem below_injective (place : SimulatedPlace parent site) : Function.Injective place.below := by
  intro i j h
  apply place.children_injective
  simpa only [place.below_parent] using congrArg parent h

theorem preliminary_injective (place : SimulatedPlace parent site) :
    Function.Injective place.preliminary := by
  intro i j h
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals exfalso
  all_goals simp [preliminary] at h
  all_goals
    first
    | exact (by decide : (_ : Fin 8) ≠ _) (place.children_injective h)
    | exact (by decide : (_ : Fin 8) ≠ _) (place.below_injective h)
    | exact place.disjoint _ _ h
    | exact place.disjoint _ _ h.symm

theorem free_ne_preliminary (place : SimulatedPlace parent site) (i : Fin 3) (j : Fin 11) :
    place.free i ≠ place.preliminary j := by
  intro h
  fin_cases i <;> fin_cases j
  all_goals simp [free,preliminary] at h
  all_goals
    first
    | exact (by decide : (_ : Fin 8) ≠ _) (place.children_injective h)
    | exact (by decide : (_ : Fin 8) ≠ _) (place.below_injective h)
    | exact place.disjoint _ _ h
    | exact place.disjoint _ _ h.symm

theorem colours_balanced (place : SimulatedPlace parent site) (label : V → ℤ) (p X W : ℤ)
    (hp : label site = p)
    (hPre : ∀ i, label (place.preliminary i) = simulatedPrelim p X i)
    (hFree : ∀ i, label (place.free i) = simulatedFree p X W i) :
    (List.ofFn (fun i => label (parent (place.preliminary i))+label (place.preliminary i)) ++
        List.ofFn (fun i => label (parent (place.free i))+label (place.free i))).Perm
      (List.ofFn (label ∘ place.preliminary) ++ List.ofFn (label ∘ place.free)) := by
  have hPreParent (i : Fin 11) :
      label (parent (place.preliminary i)) = simulatedPrelimParent p X i := by
    have h₂ := hPre (2 : Fin 11)
    have h₃ := hPre (3 : Fin 11)
    have h₄ := hPre (4 : Fin 11)
    have h₀ := hPre (0 : Fin 11)
    fin_cases i <;>
      simp [preliminary,place.child_parent,place.below_parent,simulatedPrelimParent,simulatedPrelim,
        hp] at h₂ h₃ h₄ h₀ ⊢ <;> assumption
  have hFreeParent (i : Fin 3) :
      label (parent (place.free i)) = simulatedFreeParent p X i := by
    have h₁ := hPre (1 : Fin 11)
    have h₆ := hPre (6 : Fin 11)
    fin_cases i <;>
      simp [free,preliminary,place.child_parent,place.below_parent,simulatedFreeParent,
        simulatedPrelim,hp] at h₁ h₆ ⊢ <;> assumption
  have h₁ : label ∘ place.preliminary = simulatedPrelim p X := funext hPre
  have h₂ : label ∘ place.free = simulatedFree p X W := funext hFree
  simpa only [hPreParent,hFreeParent,hPre,hFree,h₁,h₂] using
    (simulatedPrelim_neutral p X).append (simulatedFree_neutral p X W)

end SimulatedPlace

end HarmoniousTrees.Compact
