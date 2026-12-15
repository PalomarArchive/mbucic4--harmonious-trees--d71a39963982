module

public import HarmoniousTrees.CaterpillarLabels
public import HarmoniousTrees.CaterpillarGraph
public import HarmoniousTrees.CaterpillarDelete

@[expose] public section

/-! The caterpillar case of the bounded two-hub construction. -/

namespace HarmoniousTrees

variable {V : Type*} [Finite V] {G : SimpleGraph V} {g b : V}

theorem rainbow_of_caterpillar_path (hTree : G.IsTree) (p : G.Walk g b) (hp : p.IsPath)
    (hOff : ∀ w ∉ p.support, (G.neighborSet w).Subsingleton) :
    ∃ label : V → ZMod (Nat.card V), IsRainbowBijection G label := by
  let : Fintype V := Fintype.ofFinite V
  obtain ⟨edges, order, cover⟩ := caterpillar_order_of_hub_path hTree p hp hOff
  exact order.rainbow_of_order cover

/-- A direct leaf off the spine can be deleted before constructing the
rainbow bijection and restored at the harmonious modulus. -/
theorem both_of_caterpillar_hub_path (hTree : G.IsTree) (p : G.Walk g b) (hp : p.IsPath)
    (hOff : ∀ w ∉ p.support, (G.neighborSet w).Subsingleton)
    (hLeaves : 2 ≤ (leafNeighbours G g).ncard) :
    (∃ label : V → ZMod (Nat.card V), IsRainbowBijection G label) ∧
    (∃ label : V → ZMod (Nat.card V - 1), IsHarmoniousLabelling G label) := by
  refine ⟨rainbow_of_caterpillar_path hTree p hp hOff, ?_⟩
  obtain ⟨leaf, hLeaf, hOutside⟩ := exists_direct_leaf_outside_path hTree p hp hLeaves
  obtain ⟨_, _, shorter, hShort, hOff'⟩ := caterpillar_path_after_delete p hp hOff hOutside
  have hTree' := isTree_delete_direct_leaf hTree hLeaf
  have hRainbow := rainbow_of_caterpillar_path hTree' shorter hShort hOff'
  let W := {w : V // w ≠ leaf}
  change ∃ label : W → ZMod (Nat.card W), IsRainbowBijection (G.induce {w | w ≠ leaf}) label at hRainbow
  rw [show Nat.card W = Nat.card V - 1 from card_delete_vertex leaf] at hRainbow
  have hN : 2 ≤ Nat.card V :=
    hLeaves.trans (by simpa only [Set.ncard_univ] using
      Set.ncard_le_ncard (Set.subset_univ (leafNeighbours G g)))
  exact harmonious_of_direct_leaf_rainbow hTree hLeaf hN hRainbow

end HarmoniousTrees
