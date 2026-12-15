module

public import HarmoniousTrees.RootedOrientation
public import HarmoniousTrees.BoundedSkeletonGraph

@[expose] public section

/-! The child-weight ordering and retained-vertex bound for compact pairing. -/

namespace HarmoniousTrees.Compact

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {root : V}

def children (orientation : RootedOrientation G root) (v : V) : Finset {w // w ≠ root} :=
  Finset.univ.filter fun w => orientation.parent w = v

noncomputable def removedHubLeaves (G : SimpleGraph V) (hubs : Finset V) : Finset V :=
  hubs.biUnion (directLeavesFinset G)

theorem removedHubLeaves_card (G : SimpleGraph V) (hubs : Finset V) :
    (removedHubLeaves G hubs).card = ∑ v ∈ hubs, (leafNeighbours G v).ncard := by
  unfold removedHubLeaves
  rw [Finset.card_biUnion (fun _ _ _ _ h => directLeavesFinset_disjoint h)]
  exact Finset.sum_congr rfl (fun v _ => directLeavesFinset_card G v)

/-- All children of nonhubs are outside the removed hub leaf sets. Their
unique parent assignments charge each such vertex at most once. -/
theorem sum_child_weights_le_remainder (orientation : RootedOrientation G root)
    (hubs nonhubs : Finset V) (hDisjoint : Disjoint nonhubs hubs) :
    ∑ v ∈ nonhubs, (children orientation v).card ≤
      Fintype.card V - ∑ v ∈ hubs, (leafNeighbours G v).ncard := by
  let removed := removedHubLeaves G hubs
  let kept := Finset.univ \ removed
  let kids := (Finset.univ : Finset {w : V // w ≠ root}).filter (fun w => orientation.parent w ∈ nonhubs)
  have hKids : ∑ v ∈ nonhubs, (children orientation v).card = kids.card :=
    Finset.sum_card_fiberwise_eq_card_filter Finset.univ nonhubs orientation.parent
  have hMap (w : {v : V // v ≠ root}) (hw : w ∈ kids) : w.val ∈ kept := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _, fun he => ?_⟩
    obtain ⟨v, hv, hLeaf⟩ := Finset.mem_biUnion.mp he
    have hOwner := (mem_directLeavesFinset.mp hLeaf).2 _ (orientation.adjacent w)
    have hN := (Finset.mem_filter.mp hw).2
    exact Finset.disjoint_left.mp hDisjoint (hOwner ▸ hN) hv
  have hKeepCard : kept.card = Fintype.card V - ∑ v ∈ hubs, (leafNeighbours G v).ncard := by
    rw [← removedHubLeaves_card]
    exact Finset.card_sdiff_of_subset (Finset.subset_univ _)
  rw [hKids, ← hKeepCard]
  exact Finset.card_le_card_of_injOn Subtype.val hMap Subtype.val_injective.injOn

variable {W : Type*} [Fintype W]

/-- Enumerate by decreasing child weight, with ties broken by a finite
enumeration. The first vertex has rank one. -/
theorem exists_decreasing_weight_order (weight : W → ℕ) :
    ∃ order : Fin (Fintype.card W) ≃ W, Antitone (weight ∘ order) := by
  let total := ∑ w, weight w
  let opposite (w : W) := total - weight w
  let order := RootedOrientation.increasingEnumeration opposite
  have hEach (w : W) : weight w ≤ total := Finset.single_le_sum (fun x _ => Nat.zero_le (weight x)) (Finset.mem_univ w)
  refine ⟨order, fun i j hij => ?_⟩
  have hOpposite := RootedOrientation.increasingEnumeration_monotone opposite hij
  change total - weight (order i) ≤ total - weight (order j) at hOpposite
  have hI := hEach (order i)
  have hJ := hEach (order j)
  show weight (order j) ≤ weight (order i)
  omega

end HarmoniousTrees.Compact
