module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.ZMod.Basic

/-!
# Harmonious labellings of sufficiently large trees

Graham and Sloane asked whether every tree with at least one edge has
a harmonious labelling. This is the asymptotic form of that question.
The threshold is uniform over finite trees and there is no degree bound.

For a tree with m edges, the labels are residues modulo m. Every residue
must occur on a vertex. Since the tree has m + 1 vertices, exactly one
label occurs twice. The last implication states that equal endpoint sums
can only come from the same unordered edge. Thus the m edges use every
residue exactly once as a sum.
-/

public section

namespace PalomarHarmoniousTrees

universe u

/-- Every sufficiently large finite tree admits a harmonious labelling. -/
theorem sufficiently_large_trees_are_harmonious :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      N ≤ Nat.card V → G.IsTree →
      ∃ label : V → ZMod G.edgeSet.ncard, Function.Surjective label ∧
        ∀ ⦃v w x y : V⦄, G.Adj v w → G.Adj x y →
          label v + label w = label x + label y → s(v,w) = s(x,y) := by
  sorry

end PalomarHarmoniousTrees
