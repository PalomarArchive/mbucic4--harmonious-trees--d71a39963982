module

public import HarmoniousTrees.Compact.HubDispatch
public import HarmoniousTrees.Compact.OrdinaryHeavy

@[expose] public section

/-! The two growing-skeleton arguments may each give only a frequent conclusion.
The failure subsequence is chosen before the heavy-parent dichotomy. -/

namespace HarmoniousTrees.Compact

open Filter

def HubBranch (ordinary : Bool) : Prop :=
  ∀ (n : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (n i))), Tendsto n atTop atTop →
    (∀ i, (G i).IsTree) → ∀ profile : HubProfile n G,
    (∀ j, Tendsto (fun i => (n i : ℝ) - 1 - leafNeighbourCount (G i) (profile.hubs i j)) atTop atTop) →
    Tendsto (fun i => Nat.card (skeletonVertices (G i))) atTop atTop →
    (if ordinary then profile.SmallHeavy else ¬profile.SmallHeavy) →
    ∃ᶠ i in atTop, ∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label

theorem growing_hubs_of_branches (hOrdinary : HubBranch true) (hReservoir : HubBranch false) :
    GrowingSkeletonHubCompletion := by
  intro n G hn hTree p hStar hGrowing
  by_contra hF
  have hFreq : ∃ᶠ i in atTop, ¬∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label := by
    simpa only [Filter.Frequently, not_not] using hF
  obtain ⟨φ,hφ,hFailure⟩ := extraction_of_frequently_atTop hFreq
  let P : HubProfile (n ∘ φ) (fun i => G (φ i)) :=
    { count := p.count
      count_pos := p.count_pos
      hubs := fun i => p.hubs (φ i)
      limit := p.limit
      positive_limit := p.positive_limit
      quota_limit := fun j => (p.quota_limit j).comp hφ.tendsto_atTop
      off_hub_little_o := fun j => (p.off_hub_little_o j).comp hφ.tendsto_atTop }
  have hStar' (j : Fin P.count) :
      Tendsto (fun i => ((n ∘ φ) i : ℝ) - 1 - leafNeighbourCount (G (φ i)) (P.hubs i j)) atTop atTop :=
    (hStar j).comp hφ.tendsto_atTop
  have hSome : ∃ᶠ i in atTop, ∃ label : Fin (n (φ i)) → ZMod (n (φ i)), IsRainbowBijection (G (φ i)) label := by
    by_cases h : P.SmallHeavy
    · exact hOrdinary (n ∘ φ) (fun i => G (φ i)) (hn.comp hφ.tendsto_atTop) (fun i => hTree (φ i))
        P hStar' (hGrowing.comp hφ.tendsto_atTop) (by simpa using h)
    · exact hReservoir (n ∘ φ) (fun i => G (φ i)) (hn.comp hφ.tendsto_atTop) (fun i => hTree (φ i))
        P hStar' (hGrowing.comp hφ.tendsto_atTop) (by simpa using h)
  obtain ⟨i,hi⟩ := hSome.exists
  exact hFailure i hi

theorem finiteTrees_of_compact_branches (hDense : DenseCompletion) (hFlat : FlatQuotaCompletion)
    (hOrdinary : HubBranch true) (hReservoir : HubBranch false) : MainTheoremOnFiniteTrees :=
  finiteTrees_of_compact_with_growing_skeleton hDense hFlat (growing_hubs_of_branches hOrdinary hReservoir)

end HarmoniousTrees.Compact
