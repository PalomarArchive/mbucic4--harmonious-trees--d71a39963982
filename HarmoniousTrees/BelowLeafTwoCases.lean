module

public import HarmoniousTrees.ShallowTwoGraph
public import HarmoniousTrees.RootPairing

@[expose] public section

/-! Isolate the nonshallow cases in the last outstanding rooted branch configuration. -/

namespace HarmoniousTrees.RootedOrientation

variable {W : Type*} [Finite W] {H : SimpleGraph W} {p : W}

/-- A child of a branch root can be singled out so that its children and its siblings are leaves. -/
def ShallowAt (O : RootedOrientation H p) (u : W) : Prop :=
  ∃ z : {x : W // x ≠ p}, O.parent z = u ∧
    (∀ x : {x : W // x ≠ p}, O.parent x = u → x ≠ z → ¬O.Internal x.val) ∧
    ∀ x : {x : W // x ≠ p}, O.parent x = z.val → ¬O.Internal x.val

theorem exists_nonleaf_child_of_not_shallow (O : RootedOrientation H p) {u : W}
    (hu : O.Internal u) (hShallow : ¬ O.ShallowAt u) :
    ∃ z : {x : W // x ≠ p}, O.parent z = u ∧ O.Internal z.val := by
  classical
  by_contra h
  obtain ⟨z, hz⟩ := hu
  have hzLeaf : ¬ O.Internal z.val := fun hzInt => h ⟨z, hz, hzInt⟩
  exact hShallow ⟨z, hz, fun x hx _ hxInt => h ⟨x, hx, hxInt⟩,
    fun x hx _ => hzLeaf ⟨x, hx⟩⟩

theorem exists_deeper_nonleaf_of_not_shallow (O : RootedOrientation H p) {u : W}
    (hShallow : ¬ O.ShallowAt u) (z : {x : W // x ≠ p}) (hz : O.parent z = u)
    (hOnly : ∀ x : {x : W // x ≠ p}, O.parent x = u → x ≠ z → ¬O.Internal x.val) :
    ∃ x : {x : W // x ≠ p}, O.parent x = z.val ∧ O.Internal x.val := by
  classical
  by_contra h
  exact hShallow ⟨z, hz, hOnly, fun x hx hxInt => h ⟨x, hx, hxInt⟩⟩

theorem exists_two_internal_branches (hT : H.IsTree) (O : RootedOrientation H p)
    (hCount : (nontrivialBranchRoots H p).ncard = 2) :
    ∃ u v : O.Branch, u ≠ v ∧ O.Internal u.val.val ∧ O.Internal v.val.val ∧
      ∀ b : O.Branch, b ≠ u → b ≠ v → ¬O.Internal b.val.val := by
  obtain ⟨u, v, huv, hSet⟩ := Set.ncard_eq_two.mp hCount
  have hu : u ∈ nontrivialBranchRoots H p := by rw [hSet]; simp
  have hv : v ∈ nontrivialBranchRoots H p := by rw [hSet]; simp
  let u' : {x : W // x ≠ p} := ⟨u, (show H.Adj u p from hu.1).ne⟩
  let v' : {x : W // x ≠ p} := ⟨v, (show H.Adj v p from hv.1).ne⟩
  let U : O.Branch := ⟨u', O.parent_eq_root_of_adj u' hu.1⟩
  let V : O.Branch := ⟨v', O.parent_eq_root_of_adj v' hv.1⟩
  refine ⟨U, V, fun he => huv (congrArg (fun a : O.Branch => a.val.val) he), ?_, ?_, ?_⟩
  · apply (O.internal_iff_not_leafAt_parent hT U.val).mpr
    rw [U.property]
    exact hu.2
  · apply (O.internal_iff_not_leafAt_parent hT V.val).mpr
    rw [V.property]
    exact hv.2
  · intro b hbU hbV hI
    have hAdj := O.adjacent b.val
    have hLeaf := (O.internal_iff_not_leafAt_parent hT b.val).mp hI
    rw [b.property] at hAdj hLeaf
    have hm : b.val.val ∈ nontrivialBranchRoots H p := ⟨hAdj, hLeaf⟩
    rw [hSet] at hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    exact hm.elim (fun h => hbU (Subtype.ext (Subtype.ext h))) (fun h => hbV (Subtype.ext (Subtype.ext h)))

end HarmoniousTrees.RootedOrientation

namespace HarmoniousTrees

open RootedOrientation

/-- It suffices to handle two nonshallow branches at the neighbour of the root leaf. -/
theorem rootedBelowLeaf_two_of_nonshallow
    (hDeep : ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.IsTree → ∀ g p (h : IsLeafAt G g p),
      ∀ (O : RootedOrientation (belowLeaf G g) (belowLeafRoot h)) (u v : O.Branch),
      u ≠ v → O.Internal u.val.val → O.Internal v.val.val →
      (∀ b : O.Branch, b ≠ u → b ≠ v → ¬O.Internal b.val.val) →
      ¬O.ShallowAt u.val.val → ¬O.ShallowAt v.val.val →
      ∃ label : V → ℤ, IsRootedIntegerLabelling G g label) : RootedBelowLeafCompletion 2 := by
  classical
  intro V _ G hG g p hLeaf hCount
  have hBelow := belowLeaf_isTree hG hLeaf
  let O := RootedOrientation.ofTree hBelow (belowLeafRoot hLeaf)
  obtain ⟨u, v, huv, hu, hv, hOther⟩ := O.exists_two_internal_branches hBelow hCount
  by_cases hzU : O.ShallowAt u.val.val
  · obtain ⟨z, hz, hU, hZ⟩ := hzU
    exact rootedInteger_of_shallow_two hG hLeaf O u v huv z hz hv hOther hU hZ
  by_cases hzV : O.ShallowAt v.val.val
  · obtain ⟨z, hz, hV, hZ⟩ := hzV
    exact rootedInteger_of_shallow_two hG hLeaf O v u huv.symm z hz hu
      (fun b hbV hbU => hOther b hbU hbV) hV hZ
  exact hDeep V G hG g p hLeaf O u v huv hu hv hOther hzU hzV

end HarmoniousTrees
