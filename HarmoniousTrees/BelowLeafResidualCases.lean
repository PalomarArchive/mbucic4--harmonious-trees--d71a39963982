module

public import HarmoniousTrees.RemainingClassification
public import HarmoniousTrees.RemainingOneGraph
public import HarmoniousTrees.RemainingTwoAdapter
public import HarmoniousTrees.PrunedBelowLeaf

@[expose] public section

/-!
Once the root's neighbour has two nonshallow branches and their children do
not fork, dispatch the two exceptional constructions and expose the strict
child pairing used by the other case.
-/

namespace HarmoniousTrees

open RootedOrientation

theorem rootedInteger_of_residual_or_strict_pairs {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (u v : O.Branch) (hne : u ≠ v) (hBranches : ∀ s : O.Branch, s = u ∨ s = v)
    (hu : O.Internal u.val.val) (hv : O.Internal v.val.val)
    (huDeep : ¬ O.ShallowAt u.val.val) (hvDeep : ¬ O.ShallowAt v.val.val)
    (hNoFork : ∀ w : {w : {x : V // x ≠ g} // w ≠ belowLeafRoot hLeaf},
      (O.parent w = u.val.val ∨ O.parent w = v.val.val) → ¬ O.Fork w.val) :
    (∃ label : V → ℤ, IsRootedIntegerLabelling G g label ∧ label p = 0) ∨
      ∃ pair : ChildPairs (O.children u.val.val) (O.children v.val.val) (fun w => O.Internal w.val),
        pair.HasStrictWitness := by
  rcases O.remaining_or_strict_pairs u v hne hBranches hu hv huDeep hvDeep hNoFork with
    ⟨Q, hOnly⟩ | ⟨Q, ⟨T⟩⟩ | hPairs
  · exact Or.inl (rootedInteger_of_remaining_one_child hG hLeaf O Q hOnly)
  · exact Or.inl (rootedInteger_of_remaining_two_children hG hLeaf O Q T)
  · exact Or.inr hPairs

theorem rootedInteger_of_no_child_fork_or_pruned_pairs {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (u v : O.Branch) (hne : u ≠ v)
    (hu : O.Internal u.val.val) (hv : O.Internal v.val.val)
    (hOther : ∀ b : O.Branch, b ≠ u → b ≠ v → ¬ O.Internal b.val.val)
    (huDeep : ¬ O.ShallowAt u.val.val) (hvDeep : ¬ O.ShallowAt v.val.val)
    (hNoFork : ∀ w : {w : {x : V // x ≠ g} // w ≠ belowLeafRoot hLeaf},
      (O.parent w = u.val.val ∨ O.parent w = v.val.val) → ¬ O.Fork w.val) :
    let coreO := secondZeroCoreOrientation hG hLeaf O
    let U := secondZeroCoreBranch hG hLeaf O u hu
    let W := secondZeroCoreBranch hG hLeaf O v hv
    (∃ label : V → ℤ, IsRootedIntegerLabelling G g label ∧ label p = 0) ∨
      ∃ pair : ChildPairs (coreO.children U.val.val) (coreO.children W.val.val)
        (fun w => coreO.Internal w.val), pair.HasStrictWitness := by
  dsimp only
  let coreO := secondZeroCoreOrientation hG hLeaf O
  let U := secondZeroCoreBranch hG hLeaf O u hu
  let W := secondZeroCoreBranch hG hLeaf O v hv
  have hNe' : U ≠ W := fun h => hne (congrArg (secondZeroForgetBranch hG hLeaf O) h)
  have hBranches := secondZeroCoreBranches_cover hG hLeaf O u v hu hv hOther
  have hU : coreO.Internal U.val.val := (secondZeroCoreOrientation_internal hG hLeaf O U.val).mpr hu
  have hW : coreO.Internal W.val.val := (secondZeroCoreOrientation_internal hG hLeaf O W.val).mpr hv
  have hUDeep : ¬ coreO.ShallowAt U.val.val :=
    fun h => huDeep (secondZeroCoreOrientation_shallow_imp hG hLeaf O U.val h)
  have hWDeep : ¬ coreO.ShallowAt W.val.val :=
    fun h => hvDeep (secondZeroCoreOrientation_shallow_imp hG hLeaf O W.val h)
  have hNoFork' (w : SecondZeroBelowNode hLeaf)
      (hw : coreO.parent w = U.val.val ∨ coreO.parent w = W.val.val) : ¬ coreO.Fork w.val := by
    intro hf
    have hParent : O.parent (secondZeroBelowForgetNode hLeaf w) = u.val.val ∨
        O.parent (secondZeroBelowForgetNode hLeaf w) = v.val.val := by
      rcases hw with h | h
      · exact Or.inl (congrArg secondZeroBelowForget h)
      · exact Or.inr (congrArg secondZeroBelowForget h)
    exact hNoFork _ hParent (secondZeroCoreOrientation_fork_imp hG hLeaf O w hf)
  rcases rootedInteger_of_residual_or_strict_pairs (secondZeroCore_isTree hG g p) (secondZeroCoreG_leaf hLeaf)
      coreO U W hNe' hBranches hU hW hUDeep hWDeep hNoFork' with ⟨label, hLabel, hZero⟩ | hPairs
  · exact Or.inl (restore_from_secondZeroCore hLeaf label hLabel hZero)
  · exact Or.inr hPairs

/-- The only remaining inputs for the count-two case are the two applications
of the two-chain construction. -/
theorem rootedBelowLeaf_two_of_fork_and_strict_pairs
    (forkCase : ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.IsTree →
      ∀ g p (hLeaf : IsLeafAt G g p)
      (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf)) (u v : O.Branch),
      u ≠ v → O.Internal u.val.val → O.Internal v.val.val →
      (∀ b : O.Branch, b ≠ u → b ≠ v → ¬ O.Internal b.val.val) →
      ∀ w : {w : {x : V // x ≠ g} // w ≠ belowLeafRoot hLeaf},
        O.parent w = u.val.val → O.Fork w.val → ∃ label, IsRootedIntegerLabelling G g label)
    (strictCase : ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.IsTree →
      ∀ g p (hLeaf : IsLeafAt G g p)
      (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf)) (u v : O.Branch),
      u ≠ v → (∀ b : O.Branch, b = u ∨ b = v) →
      ∀ pair : ChildPairs (O.children u.val.val) (O.children v.val.val) (fun w => O.Internal w.val),
        pair.HasStrictWitness → ∃ label : V → ℤ, IsRootedIntegerLabelling G g label ∧ label p = 0) :
    RootedBelowLeafCompletion 2 := by
  classical
  apply rootedBelowLeaf_two_of_nonshallow
  intro V _ G hG g p hLeaf O u v hne hu hv hOther huDeep hvDeep
  by_cases hFork : ∃ w : {w : {x : V // x ≠ g} // w ≠ belowLeafRoot hLeaf},
    (O.parent w = u.val.val ∨ O.parent w = v.val.val) ∧ O.Fork w.val
  · obtain ⟨w, hParent | hParent, hf⟩ := hFork
    · exact forkCase V G hG g p hLeaf O u v hne hu hv hOther w hParent hf
    · exact forkCase V G hG g p hLeaf O v u hne.symm hv hu
        (fun b hbV hbU => hOther b hbU hbV) w hParent hf
  have hNoFork (w : {w : {x : V // x ≠ g} // w ≠ belowLeafRoot hLeaf})
      (hw : O.parent w = u.val.val ∨ O.parent w = v.val.val) : ¬ O.Fork w.val :=
    fun h => hFork ⟨w, hw, h⟩
  rcases rootedInteger_of_no_child_fork_or_pruned_pairs hG hLeaf O u v hne hu hv hOther
    huDeep hvDeep hNoFork with ⟨label, hLabel, _⟩ | ⟨pair, hPair⟩
  · exact ⟨label, hLabel⟩
  · let coreO := secondZeroCoreOrientation hG hLeaf O
    let U := secondZeroCoreBranch hG hLeaf O u hu
    let W := secondZeroCoreBranch hG hLeaf O v hv
    have hNe' : U ≠ W := fun h => hne (congrArg (secondZeroForgetBranch hG hLeaf O) h)
    have hBranches := secondZeroCoreBranches_cover hG hLeaf O u v hu hv hOther
    obtain ⟨old, hOld, hOldZero⟩ := strictCase _ (secondZeroCore G g p) (secondZeroCore_isTree hG g p)
      _ _ (secondZeroCoreG_leaf hLeaf) coreO U W hNe' hBranches pair hPair
    obtain ⟨label, hLabel, _⟩ := restore_from_secondZeroCore hLeaf old hOld hOldZero
    exact ⟨label, hLabel⟩

end HarmoniousTrees
