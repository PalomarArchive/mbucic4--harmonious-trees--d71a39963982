module

public import HarmoniousTrees.Compact.HubProfile
public import HarmoniousTrees.Compact.OrdinarySeed
public import HarmoniousTrees.BoundedSkeletonGraph

@[expose] public section

/-! The complementary heavy-parent conditions in the ordinary and
reservoir branches. -/

namespace HarmoniousTrees.Compact.HubProfile

open Filter

attribute [local irreducible] ordinaryDepth ordinaryDenominator

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (profile : HubProfile n G)

noncomputable def hubVertices (i : ℕ) : Finset (Fin (n i)) :=
  Finset.univ.map (profile.hubs i)

noncomputable def coreVertices (_profile : HubProfile n G) (i : ℕ) : Finset (Fin (n i)) := by
  classical
  exact Finset.univ.filter (fun v => v ∈ skeletonVertices (G i))

noncomputable def nonhubParents (i : ℕ) : Finset (Fin (n i)) :=
  profile.coreVertices i \ profile.hubVertices i

noncomputable def heavy (i L : ℕ) : Finset (Fin (n i)) :=
  (profile.nonhubParents i).filter (fun v => L < leafNeighbourCount (G i) v)

def SmallHeavy (profile : HubProfile n G) : Prop :=
  ∃ L : ℕ, ∀ᶠ i in atTop,
    2*ordinaryDenominator*(profile.heavy i L).card < (profile.nonhubParents i).card

theorem heavy_below_reservoir_density (i L : ℕ) :
    ((profile.heavy i L).card : ℝ) <
        (1/((2*ordinaryDenominator : ℕ) : ℝ)) * (profile.nonhubParents i).card ↔
      2*ordinaryDenominator*(profile.heavy i L).card < (profile.nonhubParents i).card := by
  have hD : 0 < ((2*ordinaryDenominator : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by decide : 0 < 2) ordinaryDenominator_pos
  rw [div_mul_eq_mul_div,one_mul,lt_div_iff₀ hD,mul_comm]
  exact_mod_cast Iff.rfl

theorem not_smallHeavy_frequent_density (h : ¬profile.SmallHeavy) (L : ℕ) :
    ∃ᶠ i in atTop, (1/((2*ordinaryDenominator : ℕ) : ℝ)) * (profile.nonhubParents i).card ≤
      ((profile.heavy i L).card : ℝ) := by
  change ¬∀ᶠ i in atTop, ¬((1/((2*ordinaryDenominator : ℕ) : ℝ)) * (profile.nonhubParents i).card ≤
      ((profile.heavy i L).card : ℝ))
  intro hEventual
  exact h ⟨L,hEventual.mono (fun i hi => (profile.heavy_below_reservoir_density i L).mp
    (lt_of_not_ge hi))⟩

end HarmoniousTrees.Compact.HubProfile
