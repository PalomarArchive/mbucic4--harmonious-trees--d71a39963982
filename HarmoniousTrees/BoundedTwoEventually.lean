module

public import HarmoniousTrees.BoundedTwo
public import HarmoniousTrees.TwoHubLimits
public import HarmoniousTrees.TwoHubQuotaDivergence

@[expose] public section

/-! The bounded two-hub lemma along a sequence of finite trees. -/

open Filter
open scoped Topology

namespace HarmoniousTrees

open TwoShift

/-- The bounded two-hub lemma. The deficit is the number of vertices outside
the two direct-leaf sets. Positivity of the quotas gives their usual
interpretation as the denominator of the asymptotic hypothesis. -/
theorem eventually_both_of_bounded_two_hubs {ι : Type*} {f : Filter ι}
    (n h : ι → ℕ) (G : ∀ i, SimpleGraph (Fin (n i))) (g b : ∀ i, Fin (n i))
    (hTree : ∀ᶠ i in f, (G i).IsTree) (hDistinct : ∀ᶠ i in f, g i ≠ b i)
    {K : ℕ} (hBound : ∀ᶠ i in f, Nat.card (skeletonVertices (G i)) ≤ K)
    (hSize : Tendsto n f atTop)
    (hQuotaPos : ∀ᶠ i in f, 1 ≤ min (leafNeighbours (G i) (g i)).ncard (leafNeighbours (G i) (b i)).ncard)
    (hCount : ∀ᶠ i in f, h i + (leafNeighbours (G i) (g i)).ncard +
      (leafNeighbours (G i) (b i)).ncard = n i)
    (hSmall : Tendsto (fun i => (h i : ℝ) /
      (min (leafNeighbours (G i) (g i)).ncard (leafNeighbours (G i) (b i)).ncard : ℕ)) f (𝓝 0)) :
    ∀ᶠ i in f, (∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label) ∧
      (∃ label : Fin (n i) → ZMod (n i - 1), IsHarmoniousLabelling (G i) label) := by
  let quota (i : ι) := min (leafNeighbours (G i) (g i)).ncard (leafNeighbours (G i) (b i)).ncard
  have hEqCore : ∀ᶠ i in f, Nat.card (twoHubCore (G i) (g i) (b i)) = h i := by
    filter_upwards [hDistinct, hCount] with i hiNe hiCount
    have he := card_twoHubCore (G := G i) hiNe
    rw [Nat.card_fin] at he
    omega
  have hDeficitPos : ∀ᶠ i in f, 1 ≤ h i := by
    filter_upwards [hSize.eventually_ge_atTop 3, hTree, hQuotaPos, hEqCore]
      with i hiSize hiTree hiQuota hiCore
    have hGCount : 1 ≤ (leafNeighbours (G i) (g i)).ncard := hiQuota.trans (Nat.min_le_left _ _)
    have hg : g i ∈ skeletonVertices (G i) := hub_in_skeleton_of_one_direct_leaf hiTree.connected
      (by simpa only [Nat.card_fin] using hiSize) (by rwa [directLeavesFinset_card])
    have hPositive : 0 < (twoHubCore (G i) (g i) (b i)).ncard :=
      (Set.ncard_pos (s := twoHubCore (G i) (g i) (b i))).mpr ⟨g i, skeleton_subset_twoHubCore hg⟩
    change 0 < Nat.card (twoHubCore (G i) (g i) (b i)) at hPositive
    omega
  have hSmall' : Tendsto (fun i => (h i : ℝ) / (quota i : ℝ)) f (𝓝 0) := hSmall
  have hQuota : Tendsto quota f atTop := tendsto_quota_atTop_of_positive_ratio hDeficitPos hQuotaPos hSmall'
  have hScale := eventually_two_hub_quota hBound hSmall' hQuota
  filter_upwards [hTree, hDistinct, hEqCore, hScale] with i hiTree hiNe hiCore hiScale
  let k := Nat.card (skeletonVertices (G i))
  have hLimit : 3 * boundedTwoRadius k (Nat.card (twoHubCore (G i) (g i) (b i))) + 4 ≤ (quota i : ℤ) := by
    rw [hiCore]
    exact hiScale
  have hG := hLimit.trans (show (quota i : ℤ) ≤ ((leafNeighbours (G i) (g i)).ncard : ℤ) by
    exact_mod_cast (Nat.min_le_left (leafNeighbours (G i) (g i)).ncard (leafNeighbours (G i) (b i)).ncard))
  have hB := hLimit.trans (show (quota i : ℤ) ≤ ((leafNeighbours (G i) (b i)).ncard : ℤ) by
    exact_mod_cast (Nat.min_le_right (leafNeighbours (G i) (g i)).ncard (leafNeighbours (G i) (b i)).ncard))
  have hBoth := both_of_bounded_two_hubs (K := k) hiTree hiNe le_rfl hG hB
  rw [Nat.card_fin] at hBoth
  exact hBoth

end HarmoniousTrees
