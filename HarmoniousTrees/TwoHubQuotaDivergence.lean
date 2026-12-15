module

public import HarmoniousTrees.BoundedSkeletonGraph
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic

@[expose] public section

/-! A positive integer deficit that is negligible relative to a positive
leaf quota forces the quota to tend to infinity. -/

namespace HarmoniousTrees.TwoShift

open Filter
open scoped Topology

theorem tendsto_quota_atTop_of_positive_ratio {ι : Type*} {f : Filter ι}
    {deficit quota : ι → ℕ}
    (hDeficit : ∀ᶠ i in f, 1 ≤ deficit i)
    (hQuota : ∀ᶠ i in f, 1 ≤ quota i)
    (hRatio : Tendsto (fun i => (deficit i : ℝ) / (quota i : ℝ)) f (𝓝 0)) :
    Tendsto quota f atTop := by
  refine tendsto_atTop.2 fun k => ?_
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have hSmall := hRatio.eventually_lt_const (one_div_pos.mpr hk)
  filter_upwards [hDeficit, hQuota, hSmall] with i hd hq hr
  have hdReal : 1 ≤ (deficit i : ℝ) := by exact_mod_cast hd
  have hqReal : 0 < (quota i : ℝ) := by exact_mod_cast hq
  have hr' := (div_lt_div_iff₀ hqReal hk).mp hr
  have hScale := mul_le_mul_of_nonneg_right hdReal hk.le
  have hGoal : (k : ℝ) ≤ (quota i : ℝ) := by linarith
  exact_mod_cast hGoal

end HarmoniousTrees.TwoShift

namespace HarmoniousTrees

theorem hub_in_skeleton_of_one_direct_leaf [Finite V] {G : SimpleGraph V} {hub : V}
    (hConnected : G.Connected) (hSize : 3 ≤ Nat.card V)
    (hLeaves : 1 ≤ (directLeavesFinset G hub).card) :
    hub ∈ skeletonVertices G := by
  classical
  obtain ⟨leaf, hMem⟩ := Finset.card_pos.mp hLeaves
  have hLeaf := mem_directLeavesFinset.mp hMem
  by_contra hOutside
  have hSub : (G.neighborSet hub).Subsingleton := by
    simpa [skeletonVertices] using hOutside
  have hPair : (Set.univ : Set V) ⊆ {leaf, hub} := by
    intro v _
    change v = leaf ∨ v = hub
    by_contra! hExtra
    obtain ⟨p, hp⟩ := hConnected.exists_isPath leaf v
    have hpNonempty := SimpleGraph.Walk.not_nil_of_ne hExtra.1.symm (p := p)
    have hSnd := hLeaf.2 _ (p.adj_snd hpNonempty)
    have hHub : hub ∈ p.support :=
      hSnd ▸ List.mem_of_mem_tail (p.snd_mem_tail_support hpNonempty)
    exact hp.isTrail.notMem_support_of_subsingleton_neighborSet hLeaf.1.ne.symm
      hExtra.2.symm hSub hHub
  have hCard := Set.ncard_le_ncard hPair
  rw [Set.ncard_univ, Set.ncard_pair hLeaf.1.ne] at hCard
  omega

end HarmoniousTrees
