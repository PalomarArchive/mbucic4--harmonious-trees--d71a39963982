module

public import HarmoniousTrees.ManyBranches

@[expose] public section

/-!
Reduction of the rooted integer theorem to cores with exactly one or two
branches. Trivial branches are removed and restored using the checked
integer leaf extension.
-/

namespace HarmoniousTrees

variable {V : Type*} {G : SimpleGraph V}

def nontrivialBranchRoots (G : SimpleGraph V) (g : V) : Set V :=
  {v | G.Adj v g ∧ ¬ IsLeafAt G v g}

private theorem reachable_mem_of_closed {S : Set V}
    (hClosed : ∀ ⦃a b⦄, a ∈ S → G.Adj a b → b ∈ S) {a b : V}
    (h : G.Reachable a b) (ha : a ∈ S) : b ∈ S := by
  obtain ⟨walk⟩ := h
  induction walk with
  | nil => exact ha
  | cons hAdj _ ih => exact ih (hClosed ha hAdj)

/-- A connected graph with no nontrivial branch at `g` consists of that star. -/
theorem all_leafAt_of_no_nontrivial_branch (hG : G.Connected) (g : V)
    (hNone : nontrivialBranchRoots G g = ∅) : ∀ v, v ≠ g → IsLeafAt G v g := by
  classical
  have hLeaf (v : V) (ha : G.Adj v g) : IsLeafAt G v g := by
    by_contra hNot
    have hv : v ∈ nontrivialBranchRoots G g := ⟨ha, hNot⟩
    rw [hNone] at hv
    exact hv
  let S : Set V := insert g (G.neighborSet g)
  have hClosed ⦃a b⦄ (ha : a ∈ S) (hAdj : G.Adj a b) : b ∈ S := by
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · exact Or.inr hAdj
    · have ha' : G.Adj g a := ha
      exact Or.inl ((hLeaf a ha'.symm).2 b hAdj)
  intro v hvg
  have hv : v ∈ S := reachable_mem_of_closed hClosed (hG g v) (Or.inl rfl)
  have hv' : G.Adj g v := (Set.mem_insert_iff.mp hv).resolve_left hvg
  exact hLeaf v hv'.symm

abbrev RootCoreVertices (G : SimpleGraph V) (g : V) : Type _ :=
  ↑((leafNeighbours G g)ᶜ : Set V)

def rootCore (G : SimpleGraph V) (g : V) : SimpleGraph (RootCoreVertices G g) :=
  G.induce (leafNeighbours G g)ᶜ

def coreRoot (G : SimpleGraph V) (g : V) : RootCoreVertices G g := ⟨g, fun hv => hv.ne rfl⟩

theorem rootCore_isTree (hG : G.IsTree) (g : V) : (rootCore G g).IsTree :=
  induce_compl_leaves_isTree hG (leafNeighbours G g) ⟨g, (coreRoot G g).property⟩
    (fun _ hv => hv.subsingleton_neighborSet)

theorem rootCore_has_no_trivial_branches (g : V) (v : RootCoreVertices G g)
    (hAdj : (rootCore G g).Adj v (coreRoot G g)) : ¬ IsLeafAt (rootCore G g) v (coreRoot G g) := by
  intro hv
  have hAdj' : G.Adj v.val g := hAdj
  apply v.property
  refine ⟨hAdj', ?_⟩
  intro w hw
  have hRemain : w ∉ leafNeighbours G g := by
    intro hLeaf
    exact hAdj'.ne (hLeaf.2 _ hw.symm)
  exact congrArg Subtype.val (hv.2 ⟨w, hRemain⟩ hw)

theorem rootCore_neighbour_count (g : V) :
    ((rootCore G g).neighborSet (coreRoot G g)).ncard = (nontrivialBranchRoots G g).ncard := by
  apply Nat.card_congr
  refine ⟨fun v => ⟨v.val.val, (show G.Adj g v.val.val from v.property).symm, v.val.property⟩,
    fun v => ⟨⟨v.val, v.property.2⟩, (show G.Adj v.val g from v.property.1).symm⟩,
    fun _ => rfl, fun _ => rfl⟩

/-- The rooted theorem with trivial branches already removed and a specified core degree. -/
def RootedCoreCompletion (degree : ℕ) : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.IsTree → ∀ g,
    (∀ v, G.Adj v g → ¬ IsLeafAt G v g) → (G.neighborSet g).ncard = degree →
      ∃ label, IsRootedIntegerLabelling G g label

theorem rootedInteger_of_single_and_two_branch_cores (hOne : RootedCoreCompletion 1)
    (hTwo : RootedCoreCompletion 2) : RootedIntegerTheorem := by
  intro n G hG g
  classical
  let k := (nontrivialBranchRoots G g).ncard
  by_cases hMany : 3 ≤ k
  · obtain ⟨f, _, hf, _⟩ := rootedInteger_of_many_nonleaf_neighbours hG g hMany
    exact ⟨f, hf⟩
  · by_cases hZero : k = 0
    · have hNone : nontrivialBranchRoots G g = ∅ := (Set.ncard_eq_zero (s := nontrivialBranchRoots G g)).mp hZero
      exact rootedIntegerLabelling_star G g (all_leafAt_of_no_nontrivial_branch hG.connected g hNone)
    · have hCount := rootCore_neighbour_count (G := G) g
      have hCoreTree := rootCore_isTree hG g
      have hCoreNoLeaf := rootCore_has_no_trivial_branches (G := G) g
      have hCore : ∃ oldLabel, IsRootedIntegerLabelling (rootCore G g) (coreRoot G g) oldLabel := by
        by_cases h : k = 1
        · exact hOne _ _ hCoreTree _ hCoreNoLeaf (hCount.trans h)
        · have hk : k = 2 := by omega
          exact hTwo _ _ hCoreTree _ hCoreNoLeaf (hCount.trans hk)
      obtain ⟨oldLabel, hOld⟩ := hCore
      obtain ⟨label, hLabel, _⟩ := restoreIntegerLeavesAtRoot (leafNeighbours G g) (coreRoot G g)
        (fun _ hv => hv) oldLabel hOld
      exact ⟨label, hLabel⟩

end HarmoniousTrees
