module

public import HarmoniousTrees

/-! The proof of the asymptotic harmonious labelling theorem. -/

public section

namespace PalomarHarmoniousTrees

universe u

/-- Every sufficiently large finite tree admits a harmonious labelling. -/
theorem sufficiently_large_trees_are_harmonious :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      N ≤ Nat.card V → G.IsTree →
      ∃ label : V → ZMod G.edgeSet.ncard, Function.Surjective label ∧
        ∀ ⦃v w x y : V⦄, G.Adj v w → G.Adj x y →
          label v + label w = label x + label y → s(v,w) = s(x,y) :=
  HarmoniousTrees.sufficiently_large_trees_are_harmonious.{u}

#print axioms sufficiently_large_trees_are_harmonious

end PalomarHarmoniousTrees
