module

public import HarmoniousTrees.RootedReduction
public import HarmoniousTrees.TwoBranchSpineGraph
public import HarmoniousTrees.DeepestForkGraph

@[expose] public section

/-!
The core with two nontrivial branches, with the spine and deepest-fork
alternatives distinguished in the actual rooted orientation.
-/

namespace HarmoniousTrees

open RootedOrientation

theorem exists_two_branches {V : Type*} [Finite V] {G : SimpleGraph V} {g : V}
    (O : RootedOrientation G g) (hCount : (G.neighborSet g).ncard = 2) :
    ∃ a b : O.Branch, a ≠ b ∧ ∀ c : O.Branch, c = a ∨ c = b := by
  classical
  let equiv : O.Branch ≃ G.neighborSet g := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro b
      have hAdj := O.adjacent b.val
      rw [b.property] at hAdj
      exact ⟨b.val.val, hAdj.symm⟩
    · intro v
      have hAdj : G.Adj g v.val := v.property
      let w : {x : V // x ≠ g} := ⟨v.val, hAdj.ne.symm⟩
      exact ⟨w, O.parent_eq_root_of_adj w hAdj.symm⟩
    · intro b
      exact Subtype.ext (Subtype.ext rfl)
    · intro v
      exact Subtype.ext rfl
  let : Fintype O.Branch := Fintype.ofFinite _
  have hCard : Fintype.card O.Branch = 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr equiv]
    exact hCount
  let e : Fin 2 ≃ O.Branch := (Fintype.equivFinOfCardEq hCard).symm
  refine ⟨e 0, e 1, fun h => (by decide : (0 : Fin 2) ≠ 1) (e.injective h), ?_⟩
  intro c
  obtain ⟨i, rfl⟩ := e.surjective c
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem rootedCoreCompletion_two_of_fork
    (hForkCase : ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.IsTree →
      ∀ (g : V) (O : RootedOrientation G g) (a b : O.Branch),
      a ≠ b → (∀ c : O.Branch, c = a ∨ c = b) →
      O.Internal (O.branchRoot b).val.val → (∃ w : O.BranchVertex a, O.Fork w.val.val) →
      ∃ label, IsRootedIntegerLabelling G g label) :
    RootedCoreCompletion 2 := by
  intro V _ G hG g hNoLeaf hCount
  classical
  let O := RootedOrientation.ofTree hG g
  obtain ⟨a, b, hab, hBranches⟩ := exists_two_branches O hCount
  have hInternal (branch : O.Branch) : O.Internal (O.branchRoot branch).val.val := by
    change O.Internal branch.val.val
    have hAdj := O.adjacent branch.val
    rw [branch.property] at hAdj
    apply (O.internal_iff_not_leafAt_parent hG branch.val).mpr
    rw [branch.property]
    exact hNoLeaf _ hAdj
  by_cases hf : ∃ w : O.BranchVertex a, O.Fork w.val.val
  · exact hForkCase V G hG g O a b hab hBranches (hInternal b) hf
  · obtain ⟨label, _, hLabel, _⟩ :=
      rootedInteger_of_no_fork_two_branches hG O a b hab hBranches (hInternal a) (hInternal b)
        (fun v hv => hf ⟨v, hv⟩)
    exact ⟨label, hLabel⟩

private theorem rootedCoreCompletion_two_of_indexed_fork
    (hFork : ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.IsTree →
      ∀ (g : V) (O : RootedOrientation G g) (a b : O.Branch),
      a ≠ b → (∀ c : O.Branch, c = a ∨ c = b) →
      ∀ (D : O.DeepestForkChart a) (_ : D.Schedules) (n : ℕ), 0 < n →
      O.IndexedBranch b n → ∃ label, IsRootedIntegerLabelling G g label) :
    RootedCoreCompletion 2 := by
  apply rootedCoreCompletion_two_of_fork
  intro V _ G hG g O a b hab hBranches hInt hExists
  classical
  obtain ⟨D⟩ := O.exists_deepestForkChart a hExists
  let S := D.schedules
  let : Fintype (O.BranchVertex b) := Fintype.ofFinite _
  obtain ⟨child, hChild⟩ := hInt
  let w : O.BranchVertex b := ⟨child, O.child_branch_of (O.branchRoot b) hChild⟩
  have hne : w ≠ O.branchRoot b := by
    intro he
    have hp : O.parent child = g := by
      change O.parent w.val = g
      rw [he]
      exact b.property
    exact (O.branchRoot b).val.property (hChild.symm.trans hp)
  have : Nontrivial (O.BranchVertex b) := ⟨⟨w, O.branchRoot b, hne⟩⟩
  have hCard : 1 < Fintype.card (O.BranchVertex b) := Fintype.one_lt_card
  let n := Fintype.card (O.BranchVertex b) - 1
  let C := O.indexedBranch b n (by dsimp [n]; omega)
  exact hFork V G hG g O a b hab hBranches D S n (by dsimp [n]; omega) C

/-- Two nontrivial branches suffice for the rooted integer labelling. -/
theorem rootedCoreCompletion_two : RootedCoreCompletion 2 := by
  apply rootedCoreCompletion_two_of_indexed_fork
  intro V _ G hG g O a b hab hBranches D S n hn C
  obtain ⟨label, _, hLabel, _⟩ :=
    rootedInteger_of_two_branches_deepest_fork hG O a b hab hBranches D S hn C
  exact ⟨label, hLabel⟩

end HarmoniousTrees
