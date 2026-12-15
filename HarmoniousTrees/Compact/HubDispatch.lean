module

public import HarmoniousTrees.Compact.Reduction
public import HarmoniousTrees.Compact.BoundedSmallHubs
public import HarmoniousTrees.Compact.BoundedProfile

@[expose] public section

/-! Isolate the part of the compact hub theorem with a growing skeleton. -/

namespace HarmoniousTrees.Compact

open Filter
open scoped Topology

def GrowingSkeletonHubCompletion : Prop := ∀ (n : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (n i))),
  Tendsto n atTop atTop → (∀ i, (G i).IsTree) → ∀ profile : HubProfile n G,
  (∀ j, Tendsto (fun i => (n i : ℝ) - 1 - leafNeighbourCount (G i) (profile.hubs i j)) atTop atTop) →
  Tendsto (fun i => Nat.card (skeletonVertices (G i))) atTop atTop →
  ∀ᶠ i in atTop, ∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label

private def HubProfile.reindex {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))}
    (p : HubProfile n G) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    HubProfile (n ∘ φ) (fun i => G (φ i)) where
  count := p.count
  count_pos := p.count_pos
  hubs i := p.hubs (φ i)
  limit := p.limit
  positive_limit := p.positive_limit
  quota_limit j := (p.quota_limit j).comp hφ.tendsto_atTop
  off_hub_little_o j := (p.off_hub_little_o j).comp hφ.tendsto_atTop

theorem hub_completion_from_growing_skeleton (hUnbounded : GrowingSkeletonHubCompletion) :
    HubCompletionBeyondStar := by
  intro n G hn hTree profile hStar
  by_contra hF
  have hFreq : ∃ᶠ i in atTop, ¬∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label := by
    simpa only [Filter.Frequently, not_not] using hF
  obtain ⟨φ, hφ, hFailure⟩ := extraction_of_frequently_atTop hFreq
  let P := profile.reindex φ hφ
  have hn' : Tendsto (n ∘ φ) atTop atTop := hn.comp hφ.tendsto_atTop
  have hStar' (j : Fin P.count) :
      Tendsto (fun i => ((n ∘ φ) i : ℝ) - 1 - leafNeighbourCount (G (φ i)) (P.hubs i j)) atTop atTop :=
    (hStar j).comp hφ.tendsto_atTop
  let count (i : ℕ) := Nat.card (skeletonVertices (G (φ i)))
  by_cases hGrowing : Tendsto count atTop atTop
  · have hDone := hUnbounded (n ∘ φ) (fun i => G (φ i)) hn' (fun i => hTree (φ i)) P hStar' hGrowing
    obtain ⟨i, hi⟩ := hDone.exists
    exact hFailure i hi
  · have hBounded : ∃ K : ℕ, ∃ᶠ i in atTop, count i ≤ K := by
      rw [tendsto_atTop] at hGrowing
      push Not at hGrowing
      obtain ⟨b, hb⟩ := hGrowing
      exact ⟨b, hb.mono (fun _ hi => hi.le)⟩
    obtain ⟨K, hFQ⟩ := hBounded
    obtain ⟨ψ, hψ, hSmall⟩ := extraction_of_frequently_atTop hFQ
    let B := P.reindex ψ hψ
    let GP (i : ℕ) := G (φ (ψ i))
    have hSize : Tendsto ((n ∘ φ) ∘ ψ) atTop atTop := hn'.comp hψ.tendsto_atTop
    have hTree' (i : ℕ) : (GP i).IsTree := hTree _
    have hS : ∀ᶠ i in atTop, Nat.card (skeletonVertices (GP i)) ≤ K := Eventually.of_forall hSmall
    have hStarB (j : Fin B.count) :
        Tendsto (fun i => (((n ∘ φ) ∘ ψ) i : ℝ) - 1 - leafNeighbourCount (GP i) (B.hubs i j)) atTop atTop :=
      (hStar' j).comp hψ.tendsto_atTop
    have hDone : ∀ᶠ i in atTop, ∃ label : Fin (n (φ (ψ i))) → ZMod (n (φ (ψ i))),
        IsRainbowBijection (GP i) label := by
      rcases (show B.count = 1 ∨ B.count = 2 ∨ 3 ≤ B.count from by have := B.count_pos; omega) with
        hOne | hTwo | hThree
      · exact eventually_rainbow_of_one_bounded_profile hTree' B hOne hStarB hS
      · exact eventually_rainbow_of_two_bounded_profile hSize hTree' B hTwo hS
      · exact eventually_rainbow_of_bounded_hub_profile GP hSize hTree' B hThree hS
    obtain ⟨i, hi⟩ := hDone.exists
    exact hFailure (ψ i) hi

theorem finiteTrees_of_compact_with_growing_skeleton (hDense : DenseCompletion)
    (hFlat : FlatQuotaCompletion) (hHubs : GrowingSkeletonHubCompletion) : MainTheoremOnFiniteTrees :=
  finiteTrees_of_compact_completion_beyond_star hDense hFlat (hub_completion_from_growing_skeleton hHubs)

end HarmoniousTrees.Compact
