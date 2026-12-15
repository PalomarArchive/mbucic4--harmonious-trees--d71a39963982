module

public import HarmoniousTrees.BoundedRouting
public import HarmoniousTrees.BoundedRoutingDelete
public import HarmoniousTrees.BoundedRoutingLimits

@[expose] public section

/-! Deleting one hub leaf transfers the bounded-routing rainbow construction
to the harmonious modulus, with the same skeleton and routing width. -/

open Filter
open scoped Topology

namespace HarmoniousTrees

open BoundedSkeletonResidues BoundedRoutingLimits

private theorem hub_count_of_routing_width {V : Type} [Finite V] {G : SimpleGraph V} {k : ℕ} {g : V}
    (hWidth : routingWidth k (Nat.card ((leafNeighbours G g)ᶜ : Set V)) ≤ (Nat.card V : ℤ) - 1) :
    3 ≤ (leafNeighbours G g).ncard := by
  have hScale : (1 : ℤ) ≤ 3 * modB k + 1 := by have := modB_pos k; omega
  have hOutside := mul_le_mul_of_nonneg_right hScale
    (Int.natCast_nonneg (Nat.card ((leafNeighbours G g)ᶜ : Set V)))
  rw [one_mul] at hOutside
  have hAH := modA_gt_one k
  have hCap := routingCap_nonneg k
  have hHubCard := Set.ncard_compl_add_ncard (leafNeighbours G g)
  change Nat.card ((leafNeighbours G g)ᶜ : Set V) + _ = _ at hHubCard
  unfold routingWidth at hWidth
  omega

/-- The finite bounded-routing conditions with one unit of width slack give
both labellings of the original tree. -/
theorem both_of_bounded_skeleton_routing {V : Type} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hTree : G.IsTree) (g u v : skeletonVertices G) (hgu : g ≠ u) (hgv : g ≠ v) (huv : u ≠ v)
    (hCard : Nat.card (skeletonVertices G) = k + 3)
    (hCountU : leafBudget k ≤ (leafNeighbours G u.val).ncard)
    (hCountV : 2 * leafBudget k + 1 ≤ (leafNeighbours G v.val).ncard)
    (hUV : (leafNeighbours G u.val).ncard ≤ (leafNeighbours G v.val).ncard)
    (hWidth : routingWidth k (Nat.card ((leafNeighbours G g.val)ᶜ : Set V)) ≤ (Nat.card V : ℤ) - 1) :
    (∃ label : V → ZMod (Nat.card V), IsRainbowBijection G label) ∧
    (∃ label : V → ZMod (Nat.card V - 1), IsHarmoniousLabelling G label) := by
  classical
  have hWidthExact : 8 * modA k + modA k * modB k + 1 + modA k +
      (3 * modB k + 1) * (Nat.card ((leafNeighbours G g.val)ᶜ : Set V) : ℤ) ≤
      (Nat.card V : ℤ) - 1 := by
    simpa only [routingWidth, routingCap, add_right_comm] using hWidth
  refine ⟨rainbow_of_bounded_skeleton_routing hTree g u v hgu hgv huv hCard
    hCountU hCountV hUV (hWidthExact.trans (by omega)), ?_⟩
  have hHubCard := Set.ncard_compl_add_ncard (leafNeighbours G g.val)
  have hHub := hub_count_of_routing_width hWidth
  have hN : 2 ≤ Nat.card V := by omega
  obtain ⟨leaf, hLeaf⟩ := (Set.ncard_pos (s := leafNeighbours G g.val)).mp (by omega)
  have hKeep := hub_in_skeleton_delete_direct_leaf hLeaf hHub
  let W := {w : V // w ≠ leaf}
  let H := G.induce {w | w ≠ leaf}
  let e := skeletonDeleteDirectLeafEquiv hLeaf hKeep
  let g' := e.symm g
  let u' := e.symm u
  let v' := e.symm v
  have hCard' : Nat.card (skeletonVertices H) = k + 3 := (Nat.card_congr e).trans hCard
  have hUCard : (leafNeighbours H u'.val).ncard = (leafNeighbours G u.val).ncard :=
    leaf_count_delete_at_other_hub hLeaf hKeep u'.val (fun he => hgu (Subtype.ext he.symm))
  have hVCard : (leafNeighbours H v'.val).ncard = (leafNeighbours G v.val).ncard :=
    leaf_count_delete_at_other_hub hLeaf hKeep v'.val (fun he => hgv (Subtype.ext he.symm))
  have hRemain : Nat.card ((leafNeighbours H g'.val)ᶜ : Set W) =
      Nat.card ((leafNeighbours G g.val)ᶜ : Set V) :=
    card_off_hub_delete_direct_leaf hLeaf hKeep g'.val rfl
  have hN' : Nat.card W = Nat.card V - 1 := card_delete_vertex leaf
  have hWidth' : 8 * modA k + modA k * modB k + 1 + modA k +
      (3 * modB k + 1) * (Nat.card ((leafNeighbours H g'.val)ᶜ : Set W) : ℤ) ≤
      (Nat.card W : ℤ) := by
    rw [hRemain, hN', Nat.cast_sub (by omega : 1 ≤ Nat.card V), Nat.cast_one]
    exact hWidthExact
  have hRainbow := rainbow_of_bounded_skeleton_routing (isTree_delete_direct_leaf hTree hLeaf)
    g' u' v' (e.symm.injective.ne hgu) (e.symm.injective.ne hgv) (e.symm.injective.ne huv) hCard'
    (hUCard.symm ▸ hCountU) (hVCard.symm ▸ hCountV) (hUCard.symm ▸ hVCard.symm ▸ hUV) hWidth'
  change ∃ label : W → ZMod (Nat.card W), IsRainbowBijection H label at hRainbow
  rw [hN'] at hRainbow
  exact harmonious_of_direct_leaf_rainbow hTree hLeaf hN hRainbow

/-- The bounded-routing lemma for any sequence with a uniformly bounded
skeleton, sublinear number of vertices off the final hub leaves, and two
ordered, growing auxiliary leaf quotas. -/
theorem eventually_both_of_bounded_skeleton_routing {ι : Type*} {f : Filter ι}
    (n k : ι → ℕ) (G : ∀ i, SimpleGraph (Fin (n i)))
    (g u v : ∀ i, skeletonVertices (G i))
    (hTree : ∀ᶠ i in f, (G i).IsTree)
    (hDistinct : ∀ᶠ i in f, g i ≠ u i ∧ g i ≠ v i ∧ u i ≠ v i)
    (hCard : ∀ᶠ i in f, Nat.card (skeletonVertices (G i)) = k i + 3)
    {kMax : ℕ} (hBound : ∀ᶠ i in f, k i ≤ kMax)
    (hSize : Tendsto n f atTop)
    (hDeficit : Tendsto (fun i => (Nat.card ((leafNeighbours (G i) (g i).val)ᶜ :
      Set (Fin (n i))) : ℝ) / (n i : ℝ)) f (𝓝 0))
    (hQuota : Tendsto (fun i => (leafNeighbours (G i) (u i).val).ncard) f atTop)
    (hUV : ∀ᶠ i in f, (leafNeighbours (G i) (u i).val).ncard ≤
      (leafNeighbours (G i) (v i).val).ncard) :
    ∀ᶠ i in f, (∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label) ∧
      (∃ label : Fin (n i) → ZMod (n i - 1), IsHarmoniousLabelling (G i) label) := by
  have hCutoffs := eventually_routing_cutoffs hBound hSize hDeficit hQuota
  filter_upwards [hTree, hDistinct, hCard, hUV, hCutoffs] with i hiTree hiDist hiCard hiUV hiCut
  obtain ⟨hgu, hgv, huv⟩ := hiDist
  obtain ⟨hWidth, hMin⟩ := hiCut
  have hU : leafBudget (k i) ≤ (leafNeighbours (G i) (u i).val).ncard := by omega
  have hWidth' : routingWidth (k i) (Nat.card ((leafNeighbours (G i) (g i).val)ᶜ : Set (Fin (n i)))) ≤
      (Nat.card (Fin (n i)) : ℤ) - 1 := by simpa only [Nat.card_fin] using hWidth
  have hBoth := both_of_bounded_skeleton_routing hiTree (g i) (u i) (v i)
    hgu hgv huv hiCard hU (hMin.trans hiUV) hiUV hWidth'
  rw [Nat.card_fin] at hBoth
  exact hBoth

/-- The bounded-routing lemma in the manuscript's variables. The deficit
`h` satisfies `n = q(g) + 1 + h`, and the smaller auxiliary leaf quota tends
to infinity. -/
theorem eventually_both_of_bounded_routing {ι : Type*} {f : Filter ι}
    (n h : ι → ℕ) (G : ∀ i, SimpleGraph (Fin (n i))) (g u v : ∀ i, Fin (n i))
    (hTree : ∀ᶠ i in f, (G i).IsTree)
    (hDistinct : ∀ᶠ i in f, g i ≠ u i ∧ g i ≠ v i ∧ u i ≠ v i)
    {skeletonMax : ℕ} (hBound : ∀ᶠ i in f, Nat.card (skeletonVertices (G i)) ≤ skeletonMax)
    (hCount : ∀ᶠ i in f, n i = (leafNeighbours (G i) (g i)).ncard + 1 + h i)
    (hSmall : Tendsto (fun i => (h i : ℝ) / (n i : ℝ)) f (𝓝 0))
    (hQuota : Tendsto (fun i => (leafNeighbours (G i) (u i)).ncard) f atTop)
    (hUV : ∀ᶠ i in f, (leafNeighbours (G i) (u i)).ncard ≤ (leafNeighbours (G i) (v i)).ncard) :
    ∀ᶠ i in f, (∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label) ∧
      (∃ label : Fin (n i) → ZMod (n i - 1), IsHarmoniousLabelling (G i) label) := by
  let k (i : ι) := Nat.card (skeletonVertices (G i)) - 3
  let deficit (i : ι) := Nat.card ((leafNeighbours (G i) (g i))ᶜ : Set (Fin (n i)))
  have hSize : Tendsto n f atTop := by
    apply tendsto_atTop_mono _ hQuota
    intro i
    simpa only [Set.ncard_univ, Nat.card_fin] using
      Set.ncard_le_ncard (Set.subset_univ (leafNeighbours (G i) (u i)))
  have hCast : Tendsto (fun i => (n i : ℝ)) f atTop :=
    tendsto_natCast_atTop_atTop.comp hSize
  have hDeficit : Tendsto (fun i => (deficit i : ℝ) / (n i : ℝ)) f (𝓝 0) := by
    have hInv : Tendsto (fun i => (n i : ℝ)⁻¹) f (𝓝 0) := tendsto_inv_atTop_zero.comp hCast
    have hSum : Tendsto (fun i => (h i : ℝ) / (n i : ℝ) + (n i : ℝ)⁻¹) f (𝓝 0) := by
      simpa only [zero_add] using hSmall.add hInv
    apply hSum.congr'
    filter_upwards [hCount] with i hi
    have hCompl := Set.ncard_compl_add_ncard (leafNeighbours (G i) (g i))
    change deficit i + _ = Nat.card (Fin (n i)) at hCompl
    rw [Nat.card_fin] at hCompl
    have hDef : deficit i = h i + 1 := by omega
    rw [hDef, Nat.cast_add, Nat.cast_one, add_div, one_div]
  have hOrdinary : ∀ᶠ i in f, k i ≤ skeletonMax := hBound.mono (fun _ hi => (Nat.sub_le _ _).trans hi)
  have hCutoffs := eventually_routing_cutoffs hOrdinary hSize hDeficit hQuota
  filter_upwards [hTree, hDistinct, hUV, hCutoffs] with i hiTree hiDistinct hiUV hiCut
  obtain ⟨hgu, hgv, huv⟩ := hiDistinct
  obtain ⟨hWidth, hMin⟩ := hiCut
  have hWidth' : routingWidth (k i) (deficit i) ≤ (Nat.card (Fin (n i)) : ℤ) - 1 := by
    simpa only [Nat.card_fin] using hWidth
  have hGCount : 3 ≤ (leafNeighbours (G i) (g i)).ncard := hub_count_of_routing_width hWidth'
  have hK : 1 ≤ leafBudget (k i) := by
    have := routingCap_nonneg (k i)
    unfold leafBudget
    omega
  have hUCount : 2 ≤ (leafNeighbours (G i) (u i)).ncard := by omega
  have hGCore : g i ∈ skeletonVertices (G i) := hub_in_skeleton_of_two_direct_leaves (by
    rw [directLeavesFinset_card]; omega)
  have hUCore : u i ∈ skeletonVertices (G i) := hub_in_skeleton_of_two_direct_leaves (by
    rw [directLeavesFinset_card]; exact hUCount)
  have hVCore : v i ∈ skeletonVertices (G i) := hub_in_skeleton_of_two_direct_leaves (by
    rw [directLeavesFinset_card]; exact hUCount.trans hiUV)
  have hCard : Nat.card (skeletonVertices (G i)) = k i + 3 := by
    have hThree : ({g i, u i, v i} : Set (Fin (n i))).ncard = 3 :=
      Set.ncard_eq_three.mpr ⟨g i, u i, v i, hgu, hgv, huv, rfl⟩
    have hSubset : ({g i, u i, v i} : Set (Fin (n i))) ⊆ skeletonVertices (G i) := by
      intro w hw
      rcases (show w = g i ∨ w = u i ∨ w = v i from hw) with rfl | rfl | rfl
      · exact hGCore
      · exact hUCore
      · exact hVCore
    have hLower := Set.ncard_le_ncard hSubset
    change Nat.card ({g i, u i, v i} : Set (Fin (n i))) ≤ Nat.card (skeletonVertices (G i)) at hLower
    change Nat.card ({g i, u i, v i} : Set (Fin (n i))) = 3 at hThree
    unfold k
    omega
  have hUCutoff : leafBudget (k i) ≤ (leafNeighbours (G i) (u i)).ncard := by omega
  have hBoth := both_of_bounded_skeleton_routing hiTree ⟨g i, hGCore⟩ ⟨u i, hUCore⟩ ⟨v i, hVCore⟩
    (fun he => hgu (congrArg Subtype.val he)) (fun he => hgv (congrArg Subtype.val he))
    (fun he => huv (congrArg Subtype.val he)) hCard hUCutoff (hMin.trans hiUV) hiUV hWidth'
  rw [Nat.card_fin] at hBoth
  exact hBoth

end HarmoniousTrees
