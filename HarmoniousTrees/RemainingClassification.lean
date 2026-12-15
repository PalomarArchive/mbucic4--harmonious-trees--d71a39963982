module

public import HarmoniousTrees.BelowLeafTwoCases
public import HarmoniousTrees.RemainingTwoPartition

@[expose] public section

/-!
Selection of the six distinguished vertices in the two residual branch configurations.
-/

namespace HarmoniousTrees.RootedOrientation

variable {W : Type*} {H : SimpleGraph W} {p : W}
local notation "Node" => {v : W // v ≠ p}

def AtMostOneChild (O : RootedOrientation H p) (u : W) : Prop :=
  ∀ a b : Node, O.parent a = u → O.parent b = u → a = b

structure OneInternalOneLeaf (O : RootedOrientation H p) (u : W) where
  internal : Node
  leaf : Node
  internalParent : O.parent internal = u
  leafParent : O.parent leaf = u
  internalIsInternal : O.Internal internal.val
  leafIsLeaf : ¬ O.Internal leaf.val
  allChildren : ∀ w : Node, O.parent w = u → w = internal ∨ w = leaf

namespace OneInternalOneLeaf

variable {O : RootedOrientation H p} {u : W}

theorem leaf_ne_internal (shape : O.OneInternalOneLeaf u) : shape.leaf ≠ shape.internal :=
  fun he => shape.leafIsLeaf (he.symm ▸ shape.internalIsInternal)

theorem other_child_leaf (shape : O.OneInternalOneLeaf u) (w : Node)
    (hw : O.parent w = u) (hne : w ≠ shape.internal) : ¬ O.Internal w.val := by
  obtain rfl := (shape.allChildren w hw).resolve_left hne
  exact shape.leafIsLeaf

end OneInternalOneLeaf

noncomputable def children (O : RootedOrientation H p) [Finite W] (u : W) : Finset Node := by
  classical
  let : Fintype Node := Fintype.ofFinite _
  exact Finset.univ.filter (fun w => O.parent w = u)

@[simp] theorem mem_children (O : RootedOrientation H p) [Finite W] (u : W) (w : Node) :
    w ∈ O.children u ↔ O.parent w = u := by
  classical
  simp [children]

theorem atMostOneChild_iff_card (O : RootedOrientation H p) [Finite W] (u : W) :
    O.AtMostOneChild u ↔ (O.children u).card ≤ 1 := by
  rw [Finset.card_le_one]
  simp only [AtMostOneChild, O.mem_children]
  constructor
  · intro h a ha b hb
    exact h a b ha hb
  · intro h a b ha hb
    exact h a ha b hb

theorem oneInternalOneLeaf_of_card [Finite W] (O : RootedOrientation H p) (u : W)
    (hChildren : (O.children u).card = 2)
    (hNonleaf : ∃ w : Node, O.parent w = u ∧ O.Internal w.val)
    (hUnique : ∀ a b : Node, O.parent a = u → O.parent b = u →
      O.Internal a.val → O.Internal b.val → a = b) : Nonempty (O.OneInternalOneLeaf u) := by
  classical
  obtain ⟨a, ha, haI⟩ := hNonleaf
  obtain ⟨leaf, hLeafMem, hLeafNotSingleton⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {a}) (t := O.children u) (by simp [hChildren])
  have hLeafNe : leaf ≠ a := by simpa using hLeafNotSingleton
  have hLeafParent := (O.mem_children u leaf).mp hLeafMem
  have hLeaf : ¬ O.Internal leaf.val := fun hInt => hLeafNe (hUnique leaf a hLeafParent ha hInt haI)
  have hSubset : {a, leaf} ⊆ O.children u := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    exact hw.elim (fun he => he.symm ▸ (O.mem_children u a).mpr ha)
      (fun he => he.symm ▸ hLeafMem)
  have hEq : {a, leaf} = O.children u := Finset.eq_of_subset_of_card_le hSubset
    (by rw [hChildren]; simp [hLeafNe.symm])
  refine ⟨⟨a, leaf, ha, hLeafParent, haI, hLeaf, ?_⟩⟩
  intro w hw
  have hMem := (O.mem_children u w).mpr hw
  rw [← hEq] at hMem
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hMem

private noncomputable def remainingChartOfChildren
    (O : RootedOrientation H p) (u v : O.Branch) (hne : u ≠ v)
    (hBranches : ∀ s : O.Branch, s = u ∨ s = v)
    (a b : Node) (ha : O.parent a = u.val.val) (hb : O.parent b = v.val.val)
    (haI : O.Internal a.val) (hbI : O.Internal b.val)
    (haFork : ¬ O.Fork a.val) (hbFork : ¬ O.Fork b.val) : O.RemainingSix :=
  let aVertex : O.BranchVertex u := ⟨a, O.child_branch_of (O.branchRoot u) ha⟩
  let bVertex : O.BranchVertex v := ⟨b, O.child_branch_of (O.branchRoot v) hb⟩
  let cSpec := O.select_child haI haFork
  let dSpec := O.select_child hbI hbFork
  let cVertex : O.BranchVertex u := ⟨cSpec.choose, O.child_branch_of aVertex cSpec.choose_spec.1⟩
  let dVertex : O.BranchVertex v := ⟨dSpec.choose, O.child_branch_of bVertex dSpec.choose_spec.1⟩
  ⟨u, v, hne, hBranches, aVertex, bVertex, cVertex, dVertex, ha, hb,
    cSpec.choose_spec.1, dSpec.choose_spec.1, cSpec.choose_spec.2, dSpec.choose_spec.2⟩

theorem exists_remainingSix_of_nonshallow [Finite W]
    (O : RootedOrientation H p) (u v : O.Branch) (hne : u ≠ v)
    (hBranches : ∀ s : O.Branch, s = u ∨ s = v)
    (hu : O.Internal u.val.val) (hv : O.Internal v.val.val)
    (huDeep : ¬ O.ShallowAt u.val.val) (hvDeep : ¬ O.ShallowAt v.val.val)
    (hNoFork : ∀ w : Node, (O.parent w = u.val.val ∨ O.parent w = v.val.val) → ¬ O.Fork w.val) :
    ∃ Q : O.RemainingSix, Q.left = u ∧ Q.right = v ∧ O.Internal Q.a.val.val ∧ O.Internal Q.b.val.val := by
  obtain ⟨a, ha, haI⟩ := O.exists_nonleaf_child_of_not_shallow hu huDeep
  obtain ⟨b, hb, hbI⟩ := O.exists_nonleaf_child_of_not_shallow hv hvDeep
  exact ⟨remainingChartOfChildren O u v hne hBranches a b ha hb haI hbI
    (hNoFork a (Or.inl ha)) (hNoFork b (Or.inr hb)), rfl, rfl, haI, hbI⟩

theorem exists_remaining_oneChild [Finite W]
    (O : RootedOrientation H p) (u v : O.Branch) (hne : u ≠ v)
    (hBranches : ∀ s : O.Branch, s = u ∨ s = v)
    (hu : O.Internal u.val.val) (hv : O.Internal v.val.val)
    (huDeep : ¬ O.ShallowAt u.val.val) (hvDeep : ¬ O.ShallowAt v.val.val)
    (hNoFork : ∀ w : Node, (O.parent w = u.val.val ∨ O.parent w = v.val.val) → ¬ O.Fork w.val)
    (hOnly : O.AtMostOneChild u.val.val ∨ O.AtMostOneChild v.val.val) :
    ∃ Q : O.RemainingSix, ∀ w : Node, O.parent w = Q.u.val.val → w = Q.a.val := by
  rcases hOnly with huOnly | hvOnly
  · obtain ⟨Q, hLeft, _, _, _⟩ :=
      O.exists_remainingSix_of_nonshallow u v hne hBranches hu hv huDeep hvDeep hNoFork
    refine ⟨Q, fun w hw => huOnly w Q.a.val ?_ ?_⟩
    · change O.parent w = Q.left.val.val at hw
      rwa [hLeft] at hw
    · rw [← hLeft]
      exact Q.parent_a
  · obtain ⟨Q, hLeft, _, _, _⟩ := O.exists_remainingSix_of_nonshallow v u hne.symm
      (fun side => (hBranches side).symm) hv hu hvDeep huDeep (fun w hw => hNoFork w hw.symm)
    refine ⟨Q, fun w hw => hvOnly w Q.a.val ?_ ?_⟩
    · change O.parent w = Q.left.val.val at hw
      rwa [hLeft] at hw
    · rw [← hLeft]
      exact Q.parent_a

theorem exists_remaining_twoEach [Finite W]
    (O : RootedOrientation H p) (u v : O.Branch) (hne : u ≠ v)
    (hBranches : ∀ s : O.Branch, s = u ∨ s = v)
    (hu : O.OneInternalOneLeaf u.val.val) (hv : O.OneInternalOneLeaf v.val.val)
    (huDeep : ¬ O.ShallowAt u.val.val) (hvDeep : ¬ O.ShallowAt v.val.val)
    (hNoFork : ∀ w : Node, (O.parent w = u.val.val ∨ O.parent w = v.val.val) → ¬ O.Fork w.val) :
    ∃ Q : O.RemainingSix, Nonempty Q.TwoEach := by
  let Q := remainingChartOfChildren O u v hne hBranches hu.internal hv.internal
    hu.internalParent hv.internalParent hu.internalIsInternal hv.internalIsInternal
    (hNoFork _ (Or.inl hu.internalParent)) (hNoFork _ (Or.inr hv.internalParent))
  obtain ⟨cInternal, hcParent, hcInternal⟩ :=
    O.exists_deeper_nonleaf_of_not_shallow huDeep hu.internal hu.internalParent hu.other_child_leaf
  obtain ⟨dInternal, hdParent, hdInternal⟩ :=
    O.exists_deeper_nonleaf_of_not_shallow hvDeep hv.internal hv.internalParent hv.other_child_leaf
  have hc : cInternal = Q.c.val := by
    by_contra hNe
    exact Q.otherAChildrenLeaves cInternal hcParent hNe hcInternal
  have hd : dInternal = Q.d.val := by
    by_contra hNe
    exact Q.otherBChildrenLeaves dInternal hdParent hNe hdInternal
  obtain ⟨firstC, hFirstC⟩ := hc ▸ hcInternal
  obtain ⟨firstD, hFirstD⟩ := hd ▸ hdInternal
  let extraU : O.BranchVertex Q.left := ⟨hu.leaf, O.child_branch_of Q.u hu.leafParent⟩
  let extraV : O.BranchVertex Q.right := ⟨hv.leaf, O.child_branch_of Q.v hv.leafParent⟩
  let firstCV : O.BranchVertex Q.left := ⟨firstC, O.child_branch_of Q.c hFirstC⟩
  let firstDV : O.BranchVertex Q.right := ⟨firstD, O.child_branch_of Q.d hFirstD⟩
  exact ⟨Q, ⟨⟨extraU, extraV, hu.leafParent, hv.leafParent,
    (fun he => hu.leaf_ne_internal (congrArg Subtype.val he)),
    (fun he => hv.leaf_ne_internal (congrArg Subtype.val he)),
    hu.leafIsLeaf, hv.leafIsLeaf, hu.allChildren, hv.allChildren,
    firstCV, firstDV, hFirstC, hFirstD⟩⟩⟩

/-- Once the two roots are nonshallow and their children do not fork, the
remaining alternatives are the two explicit charts or the strict pairing. -/
theorem remaining_or_strict_pairs [Finite W]
    (O : RootedOrientation H p) (u v : O.Branch) (hne : u ≠ v)
    (hBranches : ∀ s : O.Branch, s = u ∨ s = v)
    (hu : O.Internal u.val.val) (hv : O.Internal v.val.val)
    (huDeep : ¬ O.ShallowAt u.val.val) (hvDeep : ¬ O.ShallowAt v.val.val)
    (hNoFork : ∀ w : Node, (O.parent w = u.val.val ∨ O.parent w = v.val.val) → ¬ O.Fork w.val) :
    (∃ Q : O.RemainingSix, ∀ w : Node, O.parent w = Q.u.val.val → w = Q.a.val) ∨
      (∃ Q : O.RemainingSix, Nonempty Q.TwoEach) ∨
      ∃ pair : HarmoniousTrees.ChildPairs (O.children u.val.val) (O.children v.val.val)
        (fun w => O.Internal w.val), pair.HasStrictWitness := by
  classical
  by_cases hSingleU : (O.children u.val.val).card ≤ 1
  · exact Or.inl (O.exists_remaining_oneChild u v hne hBranches hu hv huDeep hvDeep hNoFork
      (Or.inl ((O.atMostOneChild_iff_card _).mpr hSingleU)))
  by_cases hSingleV : (O.children v.val.val).card ≤ 1
  · exact Or.inl (O.exists_remaining_oneChild u v hne hBranches hu hv huDeep hvDeep hNoFork
      (Or.inr ((O.atMostOneChild_iff_card _).mpr hSingleV)))
  have huInternal := O.exists_nonleaf_child_of_not_shallow hu huDeep
  have hvInternal := O.exists_nonleaf_child_of_not_shallow hv hvDeep
  have huMember : ∃ w ∈ O.children u.val.val, O.Internal w.val := by
    simpa only [O.mem_children] using huInternal
  have hvMember : ∃ w ∈ O.children v.val.val, O.Internal w.val := by
    simpa only [O.mem_children] using hvInternal
  let leftChildren := O.children u.val.val
  let rightChildren := O.children v.val.val
  let internal (w : Node) := O.Internal w.val
  have hLeft : 2 ≤ leftChildren.card := Nat.succ_le_of_lt (Nat.lt_of_not_ge hSingleU)
  have hRight : 2 ≤ rightChildren.card := Nat.succ_le_of_lt (Nat.lt_of_not_ge hSingleV)
  by_cases hStrict : 2 < leftChildren.card ∨ 2 < rightChildren.card ∨
      1 < (leftChildren.filter internal).card ∨ 1 < (rightChildren.filter internal).card
  · obtain ⟨pair, hPair⟩ :=
      HarmoniousTrees.exists_two_child_pairs leftChildren rightChildren internal hLeft hRight huMember hvMember
    exact Or.inr (Or.inr ⟨pair, hPair hStrict⟩)
  · have huSize : leftChildren.card = 2 :=
      Nat.le_antisymm (Nat.le_of_not_gt (fun h => hStrict (Or.inl h))) hLeft
    have hvSize : rightChildren.card = 2 :=
      Nat.le_antisymm (Nat.le_of_not_gt (fun h => hStrict (Or.inr (Or.inl h)))) hRight
    have huUnique : (leftChildren.filter internal).card ≤ 1 :=
      Nat.le_of_not_gt (fun h => hStrict (Or.inr (Or.inr (Or.inl h))))
    have hvUnique : (rightChildren.filter internal).card ≤ 1 :=
      Nat.le_of_not_gt (fun h => hStrict (Or.inr (Or.inr (Or.inr h))))
    obtain ⟨U⟩ := O.oneInternalOneLeaf_of_card u.val.val huSize huInternal
      (fun a b ha hb haI hbI =>
        Finset.card_le_one_iff.mp huUnique
          (Finset.mem_filter.mpr ⟨(O.mem_children _ _).mpr ha, haI⟩)
          (Finset.mem_filter.mpr ⟨(O.mem_children _ _).mpr hb, hbI⟩))
    obtain ⟨V⟩ := O.oneInternalOneLeaf_of_card v.val.val hvSize hvInternal
      (fun a b ha hb haI hbI =>
        Finset.card_le_one_iff.mp hvUnique
          (Finset.mem_filter.mpr ⟨(O.mem_children _ _).mpr ha, haI⟩)
          (Finset.mem_filter.mpr ⟨(O.mem_children _ _).mpr hb, hbI⟩))
    exact Or.inr (Or.inl (O.exists_remaining_twoEach u v hne hBranches U V huDeep hvDeep hNoFork))

end HarmoniousTrees.RootedOrientation
