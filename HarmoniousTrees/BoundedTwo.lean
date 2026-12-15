module

public import HarmoniousTrees.IntegerGraphFlow
public import HarmoniousTrees.TwoHubFinish
public import HarmoniousTrees.TwoHubSeedSelection
public import HarmoniousTrees.TwoHubPruning
public import HarmoniousTrees.Caterpillar

@[expose] public section

/-! The finite construction for the bounded two-hub case. -/

namespace HarmoniousTrees

open TwoShift

variable {V : Type*} [Finite V] {G : SimpleGraph V} {g b : V}

def boundedTwoRadius (K h : ℕ) : ℤ :=
  let M := (4 : ℤ) ^ (K + 1) * 4 ^ K
  M + (M + 2) * h

private noncomputable def inducedImageIso (G : SimpleGraph V) {core : Set V} (used : Set core) :
    (G.induce core).induce used ≃g G.induce (Subtype.val '' used) where
  toEquiv := Equiv.ofBijective
    (fun v : used => (⟨v.val.val, ⟨v.val, v.property, rfl⟩⟩ : (Subtype.val '' used : Set V)))
    ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : (Subtype.val '' used : Set V) → V) h)), by
      rintro ⟨_, w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩⟩
  map_rel_iff' := Iff.rfl

private def castHubSeedCore {s t : Set V} (h : s = t) {u v : V} {cap : ℤ}
    (hus : u ∈ s) (hvs : v ∈ s) (hut : u ∈ t) (hvt : v ∈ t)
    (seed : HubSeedSubtree (G.induce s) ⟨u, hus⟩ ⟨v, hvs⟩ cap) :
    HubSeedSubtree (G.induce t) ⟨u, hut⟩ ⟨v, hvt⟩ cap := by
  cases h
  exact seed

private theorem rainbow_of_graph_seed {K : ℕ} (hTree : G.IsTree) (hgb : g ≠ b)
    (hg : g ∈ skeletonVertices G) (hb : b ∈ skeletonVertices G)
    (hK : Nat.card (skeletonVertices G) ≤ K)
    (seed : HubSeedSubtree (G.induce (twoHubCore G g b))
      ⟨g, skeleton_subset_twoHubCore hg⟩ ⟨b, skeleton_subset_twoHubCore hb⟩ (4 ^ (K + 1)))
    (hGQuota : 3 * boundedTwoRadius K (Nat.card (twoHubCore G g b)) + 3 ≤ (leafNeighbours G g).ncard)
    (hBQuota : 3 * boundedTwoRadius K (Nat.card (twoHubCore G g b)) + 3 ≤ (leafNeighbours G b).ncard) :
    ∃ label : V → ZMod (Nat.card V), IsRainbowBijection G label := by
  classical
  let target := twoHubCore G g b
  let start : Set V := Subtype.val '' seed.used
  let first : target := ⟨g, skeleton_subset_twoHubCore hg⟩
  let second : target := ⟨b, skeleton_subset_twoHubCore hb⟩
  let e := (inducedImageIso G seed.used).symm
  let f : start → ℤ := seed.seed.label ∘ e
  have hStart : start ⊆ target := by
    rintro v ⟨w, _, rfl⟩
    exact w.property
  have hStartG : g ∈ start := ⟨first, seed.seed.first_mem, rfl⟩
  have hStartB : b ∈ start := ⟨second, seed.seed.second_mem, rfl⟩
  have hRows : Set.range f = Set.range seed.seed.label := by
    rw [show f = seed.seed.label ∘ e from rfl, Set.range_comp, e.surjective.range_eq, Set.image_univ]
  have hCols : Set.range (fun a : (G.induce start).edgeSet => edgeSum f a.val) =
      Set.range (fun a : ((G.induce target).induce seed.used).edgeSet => edgeSum seed.seed.label a.val) := by
    have hEdge (a : (G.induce start).edgeSet) :
        edgeSum f a.val = edgeSum seed.seed.label (e.mapEdgeSet a).val := edgeSum_comp e seed.seed.label a.val
    apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      exact ⟨e.mapEdgeSet a, (hEdge a).symm⟩
    · rintro _ ⟨a, rfl⟩
      obtain ⟨a', rfl⟩ := e.mapEdgeSet.surjective a
      exact ⟨a', hEdge a'⟩
  let initial : IntegerGraphFlow G start seed.radius :=
    ⟨f, seed.seed.label_injective.comp e.injective, seed.seed.colour_injective.comp_iso e, seed.seed.direction,
      by rw [hRows, hCols]; exact seed.seed.flow⟩
  have hInitialG : initial.label ⟨g, hStartG⟩ = 0 := by
    change seed.seed.label (e ⟨g, hStartG⟩) = 0
    rw [show e ⟨g, hStartG⟩ = (⟨first, seed.seed.first_mem⟩ : seed.used) by
      apply e.symm.injective
      rw [e.symm_apply_apply]
      rfl]
    exact seed.seed.first_zero
  have hInitialB : initial.label ⟨b, hStartB⟩ = 1 := by
    change seed.seed.label (e ⟨b, hStartB⟩) = 1
    rw [show e ⟨b, hStartB⟩ = (⟨second, seed.seed.second_mem⟩ : seed.used) by
      apply e.symm.injective
      rw [e.symm_apply_apply]
      rfl]
    exact seed.seed.second_one
  let middle := start ∪ skeletonVertices G
  have hMiddle : middle ⊆ target := Set.union_subset hStart skeleton_subset_twoHubCore
  have hStartConn : (G.induce start).Connected := e.connected_iff.mpr seed.tree.connected
  have hMiddleConn : (G.induce middle).Connected := SimpleGraph.induce_union_connected hStartConn.preconnected
    (skeleton_isTree hTree hg).connected.preconnected ⟨g, hStartG, hg⟩
  have hMore : middle.ncard - start.ncard ≤ K := by
    have hUnion := Set.ncard_union_le start (skeletonVertices G)
    change middle.ncard ≤ start.ncard + Nat.card (skeletonVertices G) at hUnion
    omega
  have hSeedRadius : 1 ≤ seed.radius := seed.seed.radius_pos
  obtain ⟨expanded, hExpanded⟩ := initial.extend_connected hTree.isAcyclic hStartConn hMiddleConn
    Set.subset_union_left hSeedRadius
  let M : ℤ := (4 : ℤ) ^ (K + 1) * 4 ^ K
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hExpandRadius : (4 : ℤ) ^ (middle.ncard - start.ncard) * seed.radius ≤ M := by
    unfold M
    rw [mul_comm ((4 : ℤ) ^ (K + 1))]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hMore) seed.radius_le (by omega) (by positivity)
  let capped := expanded.enlarge hExpandRadius
  have hParent (x : V) (hx : x ∈ target \ middle) :
      ∃ y : middle, IsLeafAt G x y.val ∧ |capped.label y| ≤ M := by
    have hOutside : x ∉ skeletonVertices G := fun h => hx.2 (Or.inr h)
    obtain ⟨y, hy, hLeaf⟩ := outside_skeleton_leaf_at_skeleton hTree.connected hg hOutside
    let y' : middle := ⟨y, Or.inr hy⟩
    exact ⟨y', hLeaf, abs_le.mpr (capped.flow.rows ⟨y', rfl⟩)⟩
  obtain ⟨done, hDone⟩ := capped.extend_leaf_set hMiddle hM hM hParent
  let radius := boundedTwoRadius K (Nat.card target)
  have hDoneRadius : M + (M + 2) * (target.ncard - middle.ncard : ℕ) ≤ radius := by
    change M + (M + 2) * (target.ncard - middle.ncard : ℕ) ≤ M + (M + 2) * target.ncard
    apply add_le_add le_rfl
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le target.ncard middle.ncard) (by omega)
  let result := done.enlarge hDoneRadius
  have hZero : result.label first = 0 :=
    (hDone ⟨g, Or.inl hStartG⟩).trans ((hExpanded ⟨g, hStartG⟩).trans hInitialG)
  have hOne : result.label second = 1 :=
    (hDone ⟨b, Or.inl hStartB⟩).trans ((hExpanded ⟨b, hStartB⟩).trans hInitialB)
  let : Nonempty V := ⟨g⟩
  let : NeZero (Nat.card V) := ⟨Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩⟩
  have hRadius : 0 ≤ radius := by
    change 0 ≤ M + (M + 2) * Nat.card target
    positivity
  exact rainbow_of_two_hub_integer_flow rfl _ _ (leafNeighbours_disjoint_of_ne hgb) first second
    (fun v => v.property) (fun v => v.property) result.label result.labels_injective
    result.colours_injective hZero hOne radius hRadius result.direction result.flow hGQuota hBQuota

theorem rainbow_of_bounded_two_hubs {K : ℕ} (hTree : G.IsTree) (hgb : g ≠ b)
    (hK : Nat.card (skeletonVertices G) ≤ K)
    (hGQuota : 3 * boundedTwoRadius K (Nat.card (twoHubCore G g b)) + 3 ≤ (leafNeighbours G g).ncard)
    (hBQuota : 3 * boundedTwoRadius K (Nat.card (twoHubCore G g b)) + 3 ≤ (leafNeighbours G b).ncard) :
    ∃ label : V → ZMod (Nat.card V), IsRainbowBijection G label := by
  classical
  have hR : 0 ≤ boundedTwoRadius K (Nat.card (twoHubCore G g b)) := by unfold boundedTwoRadius; positivity
  have hg : g ∈ skeletonVertices G := hub_in_skeleton_of_two_direct_leaves (by
    rw [directLeavesFinset_card]; omega)
  have hb : b ∈ skeletonVertices G := hub_in_skeleton_of_two_direct_leaves (by
    rw [directLeavesFinset_card]; omega)
  let target := twoHubCore G g b
  let first : target := ⟨g, skeleton_subset_twoHubCore hg⟩
  let second : target := ⟨b, skeleton_subset_twoHubCore hb⟩
  have hPruned : (G.induce target).IsTree := twoHubCore_isTree hTree hg
  obtain ⟨p, hp⟩ := hPruned.connected.exists_isPath first second
  have hpK : p.length + 1 ≤ K := (induced_path_order_le_original_skeleton p hp hg hb).trans hK
  by_cases hOff : ∀ w ∉ p.support, ((G.induce target).neighborSet w).Subsingleton
  · let lift := (SimpleGraph.Embedding.induce (G := G) target).toHom
    exact rainbow_of_caterpillar_path hTree (p.map lift) (hp.map Subtype.val_injective)
      (off_path_subsingleton_of_twoHubCore rfl rfl p hOff)
  · have hNonleaf : ∃ w ∉ p.support, ¬ ((G.induce target).neighborSet w).Subsingleton := by
      by_contra hn
      exact hOff (fun w hw => not_not.mp (fun h => hn ⟨w, hw, h⟩))
    have hDistinct : first ≠ second := fun h => hgb (congrArg Subtype.val h)
    obtain hSeed | hSeed := exists_hub_seed_subtree hPruned p hp hDistinct hNonleaf
    · obtain ⟨s⟩ := hSeed
      let s' : HubSeedSubtree (G.induce target) first second (4 ^ (K + 1)) :=
        ⟨s.used, s.radius, s.radius_le.trans (pow_le_pow_right₀ (by norm_num) (by omega)), s.tree, s.seed⟩
      exact rainbow_of_graph_seed hTree hgb hg hb hK s' hGQuota hBQuota
    · obtain ⟨s⟩ := hSeed
      have hSwap : twoHubCore G b g = target := by simp only [target, twoHubCore, Set.union_comm]
      have hSwap' : Nat.card (twoHubCore G b g) = Nat.card target := by rw [hSwap]
      let s' : HubSeedSubtree (G.induce target) second first (4 ^ (K + 1)) :=
        ⟨s.used, s.radius, s.radius_le.trans (pow_le_pow_right₀ (by norm_num) (by omega)), s.tree, s.seed⟩
      let reversed : HubSeedSubtree (G.induce (twoHubCore G b g))
          ⟨b, skeleton_subset_twoHubCore hb⟩ ⟨g, skeleton_subset_twoHubCore hg⟩ (4 ^ (K + 1)) := by
        exact castHubSeedCore hSwap.symm second.property first.property
          (skeleton_subset_twoHubCore hb) (skeleton_subset_twoHubCore hg) s'
      exact rainbow_of_graph_seed hTree hgb.symm hb hg hK reversed (by rwa [hSwap']) (by rwa [hSwap'])

/-- One unit of quota slack lets us delete and restore a direct hub leaf. -/
theorem both_of_bounded_two_hubs {K : ℕ} (hTree : G.IsTree) (hgb : g ≠ b)
    (hK : Nat.card (skeletonVertices G) ≤ K)
    (hGQuota : 3 * boundedTwoRadius K (Nat.card (twoHubCore G g b)) + 4 ≤ (leafNeighbours G g).ncard)
    (hBQuota : 3 * boundedTwoRadius K (Nat.card (twoHubCore G g b)) + 4 ≤ (leafNeighbours G b).ncard) :
    (∃ label : V → ZMod (Nat.card V), IsRainbowBijection G label) ∧
    (∃ label : V → ZMod (Nat.card V - 1), IsHarmoniousLabelling G label) := by
  classical
  refine ⟨rainbow_of_bounded_two_hubs hTree hgb hK (by omega) (by omega), ?_⟩
  have hRadius : 0 ≤ boundedTwoRadius K (Nat.card (twoHubCore G g b)) := by unfold boundedTwoRadius; positivity
  have hHub : 3 ≤ (leafNeighbours G g).ncard := by omega
  have hTotal : 2 ≤ Nat.card V := by
    have := Set.ncard_compl_add_ncard (leafNeighbours G g)
    omega
  obtain ⟨leaf, hLeaf⟩ := (Set.ncard_pos (s := leafNeighbours G g)).mp (by omega)
  have hKeep := hub_in_skeleton_delete_direct_leaf hLeaf hHub
  have hOther : b ≠ leaf := by
    intro h
    have hB : 2 ≤ (leafNeighbours G b).ncard := by omega
    have hb : b ∈ skeletonVertices G := hub_in_skeleton_of_two_direct_leaves (by
      rw [directLeavesFinset_card]; exact hB)
    exact leaf_outside_skeleton hLeaf (h ▸ hb)
  let W := {w : V // w ≠ leaf}
  let H := G.induce {w | w ≠ leaf}
  let g' : W := ⟨g, hLeaf.ne.symm⟩
  let b' : W := ⟨b, hOther⟩
  have hgb' : g' ≠ b' := fun h => hgb (congrArg Subtype.val h)
  have hK' : Nat.card (skeletonVertices H) ≤ K :=
    (Nat.card_congr (skeletonDeleteDirectLeafEquiv hLeaf hKeep)).le.trans hK
  have hG' : (leafNeighbours H g').ncard + 1 = (leafNeighbours G g).ncard := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, image_leafNeighbours_delete_direct_leaf hLeaf hKeep]
    exact Set.ncard_sdiff_singleton_add_one hLeaf
  have hB' : (leafNeighbours H b').ncard = (leafNeighbours G b).ncard :=
    leaf_count_delete_at_other_hub hLeaf hKeep b' hgb.symm
  have hSize' : Nat.card W = Nat.card V - 1 := card_delete_vertex leaf
  have hCore' : Nat.card (twoHubCore H g' b') = Nat.card (twoHubCore G g b) := by
    have hBefore := card_twoHubCore (G := G) hgb
    have hAfter := card_twoHubCore (G := H) hgb'
    change _ + _ + _ = Nat.card W at hAfter
    omega
  have hTree' : H.IsTree := isTree_delete_direct_leaf hTree hLeaf
  have after := rainbow_of_bounded_two_hubs (G := H) hTree' hgb' hK'
    (by rw [hCore']; omega) (by rw [hCore', hB']; omega)
  change ∃ label : W → ZMod (Nat.card W), IsRainbowBijection H label at after
  rw [hSize'] at after
  exact harmonious_of_direct_leaf_rainbow hTree hLeaf hTotal after

end HarmoniousTrees
