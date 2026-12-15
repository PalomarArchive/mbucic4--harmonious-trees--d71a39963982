module

public import HarmoniousTrees.RootedReduction
public import HarmoniousTrees.ShallowGraph

@[expose] public section

/-!
In a rooted core with exactly one branch, split on the number of nontrivial
branches at its first vertex. The zero and at-least-three cases are fully
discharged on Mathlib graphs here.
-/

namespace HarmoniousTrees

variable {V : Type*} {G : SimpleGraph V}

def belowLeaf (G : SimpleGraph V) (g : V) : SimpleGraph {v : V // v ≠ g} :=
  G.induce {v | v ≠ g}

def belowLeafRoot {g p : V} (hLeaf : IsLeafAt G g p) : {v : V // v ≠ g} :=
  ⟨p, hLeaf.ne.symm⟩

theorem belowLeaf_isTree (hG : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p) :
    (belowLeaf G g).IsTree := by
  apply induce_compl_leaves_isTree hG ({g} : Set V)
  · exact ⟨p, hLeaf.ne.symm⟩
  · intro v hv
    have hv' : v = g := hv
    subst v
    exact hLeaf.subsingleton_neighborSet

theorem exists_leafAt_of_one_neighbour [Finite V] (g : V) (hOne : (G.neighborSet g).ncard = 1) :
    ∃ p, IsLeafAt G g p := by
  obtain ⟨p, hp⟩ := Set.ncard_eq_one.mp hOne
  have hAdj : p ∈ G.neighborSet g := by rw [hp]; simp
  refine ⟨p, hAdj, ?_⟩
  intro v hAdj
  have hMem : v ∈ G.neighborSet g := hAdj
  rwa [hp] at hMem

theorem rootedInteger_of_zero_nontrivial_below_leaf [Finite V] (hG : G.IsTree) {g p : V}
    (hLeaf : IsLeafAt G g p)
    (hZero : (nontrivialBranchRoots (belowLeaf G g) (belowLeafRoot hLeaf)).ncard = 0) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label := by
  have hNone := (Set.ncard_eq_zero (s := nontrivialBranchRoots (belowLeaf G g) (belowLeafRoot hLeaf))).mp hZero
  have hBelow := belowLeaf_isTree hG hLeaf
  have hBelowLeaves := all_leafAt_of_no_nontrivial_branch hBelow.connected (belowLeafRoot hLeaf) hNone
  obtain ⟨label, _, hLabel⟩ := rootedInteger_of_single_star_branch hLeaf.1 hLeaf.2 (by
    intro v hvG hvP
    have hv : (⟨v, hvG⟩ : {v : V // v ≠ g}) ≠ belowLeafRoot hLeaf :=
      fun he => hvP (congrArg Subtype.val he)
    have h := hBelowLeaves ⟨v, hvG⟩ hv
    refine ⟨h.1, ?_⟩
    intro w hw
    have hwG : w ≠ g := by
      intro he
      subst w
      exact hvP (hLeaf.2 _ hw.symm)
    exact congrArg Subtype.val (h.2 ⟨w, hwG⟩ hw))
  exact ⟨label, hLabel⟩

/-- A first vertex below the root with the specified number of nontrivial subbranches. -/
def RootedBelowLeafCompletion (count : ℕ) : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.IsTree → ∀ g p (h : IsLeafAt G g p),
    (nontrivialBranchRoots (belowLeaf G g) (belowLeafRoot h)).ncard = count →
      ∃ label : V → ℤ, IsRootedIntegerLabelling G g label

theorem single_branch_core_of_two_remaining_degrees (hOne : RootedBelowLeafCompletion 1)
    (hTwo : RootedBelowLeafCompletion 2) : RootedCoreCompletion 1 := by
  intro V _ G hG g _ hCount
  obtain ⟨p, hLeaf⟩ := exists_leafAt_of_one_neighbour g hCount
  let k := (nontrivialBranchRoots (belowLeaf G g) (belowLeafRoot hLeaf)).ncard
  by_cases hMany : 3 ≤ k
  · exact rootedInteger_of_one_branch_before_many hG hLeaf hMany
  · by_cases hZero : k = 0
    · exact rootedInteger_of_zero_nontrivial_below_leaf hG hLeaf hZero
    · by_cases h : k = 1
      · exact hOne V G hG g p hLeaf h
      · exact hTwo V G hG g p hLeaf (by omega)

end HarmoniousTrees
