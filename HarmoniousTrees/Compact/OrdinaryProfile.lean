module

public import HarmoniousTrees.Compact.HubDispatch
public import HarmoniousTrees.Compact.OrdinaryHeavy
public import HarmoniousTrees.Compact.OrdinaryOrientation

@[expose] public section

/-! The exact small-heavy condition and the corresponding initial
geometry for the growing-skeleton hub profile. -/

namespace HarmoniousTrees.Compact.HubProfile

open Filter Finset
open scoped BigOperators Topology

attribute [local irreducible] ordinaryDepth ordinaryDenominator

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (profile : HubProfile n G)

noncomputable def offHubVertices (i : ℕ) : Finset (Fin (n i)) :=
  Finset.univ \ Finset.univ.biUnion (fun j : Fin profile.count =>
    directLeavesFinset (G i) (profile.hubs i j))

theorem hubVertices_card (i : ℕ) : (profile.hubVertices i).card = profile.count := by
  simp [hubVertices]

theorem coreVertices_card (i : ℕ) :
    (profile.coreVertices i).card = Nat.card (skeletonVertices (G i)) := by
  classical
  have hSet : (profile.coreVertices i : Set (Fin (n i))) = skeletonVertices (G i) := by
    ext v
    simp [coreVertices]
  rw [← Set.ncard_coe_finset,hSet,Nat.card_coe_set_eq]

theorem core_subset_offHub (i : ℕ) : profile.coreVertices i ⊆ profile.offHubVertices i := by
  classical
  intro v hv
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
  rintro h
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp h
  have hSk : v ∈ skeletonVertices (G i) := by simpa [coreVertices] using hv
  exact leaf_outside_skeleton (mem_directLeavesFinset.mp hj) hSk

theorem offHubVertices_card (i : ℕ) :
    ((profile.offHubVertices i).card : ℝ) =
      (n i : ℝ) - ∑ j : Fin profile.count, (leafNeighbourCount (G i) (profile.hubs i j) : ℝ) := by
  classical
  let leaves := fun j : Fin profile.count => directLeavesFinset (G i) (profile.hubs i j)
  have hDis : ((Finset.univ : Finset (Fin profile.count)) : Set (Fin profile.count)).PairwiseDisjoint leaves := by
    intro a _ b _ hNe
    exact directLeavesFinset_disjoint (fun he => hNe ((profile.hubs i).injective he))
  have hN : (Finset.univ.biUnion leaves).card ≤ n i := by simpa using Finset.card_le_univ (Finset.univ.biUnion leaves)
  rw [offHubVertices,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
    Fintype.card_fin,Nat.cast_sub hN,Finset.card_biUnion hDis,Nat.cast_sum]
  simp [leaves,directLeavesFinset_card]

theorem eventually_quota_ge_const (hn : Tendsto n atTop atTop) (C : ℕ) :
    ∀ᶠ i in atTop, ∀ j : Fin profile.count, C ≤ leafNeighbourCount (G i) (profile.hubs i j) := by
  have hN : Tendsto (fun i => (n i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hEach (j : Fin profile.count) :
      ∀ᶠ i in atTop, C ≤ leafNeighbourCount (G i) (profile.hubs i j) := by
    let α := profile.limit j/2
    have hα : 0 < α := by dsimp [α]; linarith [profile.positive_limit j]
    have hLt : α < profile.limit j := by dsimp [α]; linarith [profile.positive_limit j]
    filter_upwards [(profile.quota_limit j).eventually (Ioi_mem_nhds hLt),
      hN.eventually_ge_atTop ((C:ℝ)/α+1)] with i hQ hNI
    have hN₀ : 0 < (n i : ℝ) := by
      have hh : 0 ≤ (C:ℝ)/α := by positivity
      linarith
    have h₁ : α*(n i : ℝ) < leafNeighbourCount (G i) (profile.hubs i j) :=
      (lt_div_iff₀ hN₀).mp hQ
    have h₂ : (C:ℝ) ≤ α*(n i : ℝ) := by
      have h := (div_le_iff₀ hα).mp (show (C:ℝ)/α ≤ (n i:ℝ) by linarith)
      rwa [mul_comm]
    exact_mod_cast h₂.trans h₁.le
  simpa using (Set.finite_univ : (Set.univ : Set (Fin profile.count)).Finite).eventually_all.mpr
    (fun j _ => hEach j)

theorem eventually_hubs_in_skeleton (hn : Tendsto n atTop atTop) :
    ∀ᶠ i in atTop, ∀ j, profile.hubs i j ∈ skeletonVertices (G i) := by
  filter_upwards [profile.eventually_quota_ge_const hn 2] with i h j
  exact hub_in_skeleton_of_two_direct_leaves (by simpa [directLeavesFinset_card] using h j)

theorem eventually_offHub_small (hn : Tendsto n atTop atTop) (C : ℝ) (hC : 0 < C) (j : Fin profile.count) :
    ∀ᶠ i in atTop, (profile.offHubVertices i).card <
      C*(leafNeighbourCount (G i) (profile.hubs i j) : ℝ) := by
  filter_upwards [(profile.off_hub_little_o j).eventually (Iio_mem_nhds hC),
    profile.eventually_quota_ge_const hn 1] with i hi hq
  rw [← profile.offHubVertices_card i] at hi
  have hQ : 0 < (leafNeighbourCount (G i) (profile.hubs i j) : ℝ) := by
    exact_mod_cast (show 0 < leafNeighbourCount (G i) (profile.hubs i j) from hq j)
  exact (div_lt_iff₀ hQ).mp hi

theorem eventually_ordinary_trunk
    (hn : Tendsto n atTop atTop) (hTree : ∀ i, (G i).IsTree)
    (hGrowing : Tendsto (fun i => Nat.card (skeletonVertices (G i))) atTop atTop)
    (hFew : profile.SmallHeavy) (rootIndex : Fin profile.count) (M : ℕ) :
    ∃ L : ℕ, ∀ᶠ i in atTop,
      letI : Fintype (skeletonVertices (G i)) := Fintype.ofFinite _
      ∃ hr : profile.hubs i rootIndex ∈ skeletonVertices (G i),
      ∃ (H ends : Finset (skeletonVertices (G i))) (layer : ℕ),
        let P := ParentDepth.skeletonOrientation (hTree i) hr
        ∃ hg : P.root ∈ H,
          (∀ v : skeletonVertices (G i), v ∈ H ↔
            v.val ∈ profile.hubVertices i ∪ profile.heavy i L) ∧
          layer ≤ ordinaryDepth ∧
          (P.trunkLeaves H ends).card ≤ H.card+ends.card ∧
          (ordinaryDepth+1)*ends.card ≤ (P.trunk H ends).card ∧
          let D := P.trunk H ends
          let hD : P.root ∈ D := P.terminals_in_trunk (Finset.mem_union_left _ hg)
          let t := (Finset.univ.filter (fun v => P.layer hD v = layer)).card
          (∀ v, P.layer hD v ≤ ordinaryDepth) ∧
          ordinaryDepth*(H.card+(Finset.univ.filter (fun v => P.layer hD v < layer)).card) ≤ t ∧
          M ≤ t ∧ Nat.card (skeletonVertices (G i)) ≤ 2*ordinaryDenominator*t := by
  classical
  obtain ⟨L,hL⟩ := hFew
  refine ⟨L,?_⟩
  filter_upwards [profile.eventually_hubs_in_skeleton hn,hL,
    hGrowing.eventually_ge_atTop (2*ordinaryDenominator),
    hGrowing.eventually_ge_atTop (2*ordinaryDenominator*profile.count),
    hGrowing.eventually_ge_atTop (2*ordinaryDenominator*M)] with i hHub hHeavy hCore hHubs hMin
  letI : Fintype (skeletonVertices (G i)) := Fintype.ofFinite _
  let root := profile.hubs i rootIndex
  have hr : root ∈ skeletonVertices (G i) := hHub rootIndex
  let P := ParentDepth.skeletonOrientation (hTree i) hr
  let vertices := profile.hubVertices i ∪ profile.heavy i L
  let H : Finset (skeletonVertices (G i)) := Finset.univ.filter (fun v => v.val ∈ vertices)
  have hg : P.root ∈ H := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,Finset.mem_union_left _ (Finset.mem_map.mpr ⟨rootIndex,Finset.mem_univ _,rfl⟩)⟩
  have hHCard : H.card ≤ (profile.heavy i L).card+profile.count := by
    have h := Finset.card_le_card (show H.image Subtype.val ⊆ vertices by
      intro v hv
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hw).2)
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at h
    have h' := Finset.card_union_le (profile.hubVertices i) (profile.heavy i L)
    rw [profile.hubVertices_card] at h'
    change H.card ≤ _ at h
    exact h.trans (h'.trans (by omega))
  have hCard : Fintype.card (skeletonVertices (G i)) = Nat.card (skeletonVertices (G i)) :=
    Nat.card_eq_fintype_card.symm
  have hHeavy' : 2*ordinaryDenominator*(profile.heavy i L).card <
      Fintype.card (skeletonVertices (G i)) := by
    rw [hCard,← profile.coreVertices_card]
    exact hHeavy.trans_le (Finset.card_le_card Finset.sdiff_subset)
  obtain ⟨ends,layer,hLevel,hLeaves,hCover,hRadius,hDom,hLarge⟩ :=
    large_dominant_trunk_layer P H hg (hCard.symm ▸ hCore) hHeavy'
      (hCard.symm ▸ hHubs) hHCard
  refine ⟨hr,H,ends,layer,hg,fun v => by simp [H,vertices],hLevel,hLeaves,hCover,hRadius,hDom,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 2) ordinaryDenominator_pos)
    exact le_trans hMin (hCard ▸ hLarge)
  · exact hCard ▸ hLarge

end HarmoniousTrees.Compact.HubProfile
