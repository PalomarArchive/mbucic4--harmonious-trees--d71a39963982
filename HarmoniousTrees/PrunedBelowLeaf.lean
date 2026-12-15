module

public import HarmoniousTrees.RemainingGraphCertificates
public import HarmoniousTrees.BelowLeafTwoCases

@[expose] public section

/-!
Remove leaf neighbours of the second zero while retaining the original root.
-/

namespace HarmoniousTrees

open RootedOrientation

variable {V : Type*} {G : SimpleGraph V}

def secondZeroLeaves (G : SimpleGraph V) (g p : V) : Set V :=
  {v | IsLeafAt G v p ∧ v ≠ g}

abbrev SecondZeroCoreVertices (G : SimpleGraph V) (g p : V) : Type _ :=
  ↑((secondZeroLeaves G g p)ᶜ : Set V)

def secondZeroCore (G : SimpleGraph V) (g p : V) : SimpleGraph (SecondZeroCoreVertices G g p) :=
  G.induce (secondZeroLeaves G g p)ᶜ

def secondZeroCoreG (G : SimpleGraph V) (g p : V) : SecondZeroCoreVertices G g p :=
  ⟨g, fun h => h.2 rfl⟩

def secondZeroCoreP (G : SimpleGraph V) (g p : V) : SecondZeroCoreVertices G g p :=
  ⟨p, fun h => h.1.ne rfl⟩

theorem secondZeroCore_isTree (hG : G.IsTree) (g p : V) : (secondZeroCore G g p).IsTree :=
  induce_compl_leaves_isTree hG _ ⟨p, (secondZeroCoreP G g p).property⟩
    (fun _ h => h.1.subsingleton_neighborSet)

theorem secondZeroCoreG_leaf {g p : V} (hLeaf : IsLeafAt G g p) :
    IsLeafAt (secondZeroCore G g p) (secondZeroCoreG G g p) (secondZeroCoreP G g p) :=
  ⟨hLeaf.1, fun w hw => Subtype.ext (hLeaf.2 w.val hw)⟩

theorem restore_from_secondZeroCore [Finite V] {g p : V} (hLeaf : IsLeafAt G g p)
    (old : SecondZeroCoreVertices G g p → ℤ)
    (hOld : IsRootedIntegerLabelling (secondZeroCore G g p) (secondZeroCoreG G g p) old)
    (hZero : old (secondZeroCoreP G g p) = 0) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label ∧ label p = 0 :=
  restoreIntegerLeavesAtSecondZero _ (secondZeroCoreG G g p) (secondZeroCoreP G g p)
    (fun h => hLeaf.ne (congrArg Subtype.val h)) (fun _ h => h.1) old hOld hZero

theorem belowLeaf_isLeafAt_iff {g p : V} (hLeaf : IsLeafAt G g p) (u : {v : V // v ≠ g}) :
    IsLeafAt (belowLeaf G g) u (belowLeafRoot hLeaf) ↔ IsLeafAt G u.val p := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro w hw
    have hwg : w ≠ g := by
      intro he
      subst w
      have hAdj : G.Adj u.val p := h.1
      exact hAdj.ne (hLeaf.2 u.val hw.symm)
    exact congrArg Subtype.val (h.2 ⟨w, hwg⟩ hw)
  · intro h
    exact ⟨h.1, fun w hw => Subtype.ext (h.2 w.val hw)⟩

theorem secondZeroCore_isLeafAt_iff {g p : V} (u : SecondZeroCoreVertices G g p) :
    IsLeafAt (secondZeroCore G g p) u (secondZeroCoreP G g p) ↔ IsLeafAt G u.val p := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro w hw
    have hwS : w ∉ secondZeroLeaves G g p := by
      intro hRem
      have hAdj : G.Adj u.val p := h.1
      exact hAdj.ne (hRem.1.2 u.val hw.symm)
    exact congrArg Subtype.val (h.2 ⟨w, hwS⟩ hw)
  · intro h
    exact ⟨h.1, fun w hw => Subtype.ext (h.2 w.val hw)⟩

theorem secondZeroCore_below_has_no_leaf_branch {g p : V} (hLeaf : IsLeafAt G g p)
    (u : {v : SecondZeroCoreVertices G g p // v ≠ secondZeroCoreG G g p}) :
    ¬ IsLeafAt (belowLeaf (secondZeroCore G g p) (secondZeroCoreG G g p)) u
      (belowLeafRoot (secondZeroCoreG_leaf hLeaf)) := by
  intro h
  have hCoreLeaf := (belowLeaf_isLeafAt_iff (secondZeroCoreG_leaf hLeaf) u).mp h
  have hOriginal := (secondZeroCore_isLeafAt_iff u.val).mp hCoreLeaf
  exact u.val.property ⟨hOriginal, fun he => u.property (Subtype.ext he)⟩

theorem secondZeroCore_below_nontrivial_count {g p : V} (hLeaf : IsLeafAt G g p) :
    (nontrivialBranchRoots (belowLeaf (secondZeroCore G g p) (secondZeroCoreG G g p))
      (belowLeafRoot (secondZeroCoreG_leaf hLeaf))).ncard =
      (nontrivialBranchRoots (belowLeaf G g) (belowLeafRoot hLeaf)).ncard := by
  let coreLeaf := secondZeroCoreG_leaf hLeaf
  let A := nontrivialBranchRoots (belowLeaf (secondZeroCore G g p) (secondZeroCoreG G g p))
    (belowLeafRoot coreLeaf)
  let B := nontrivialBranchRoots (belowLeaf G g) (belowLeafRoot hLeaf)
  change Nat.card A = Nat.card B
  apply Nat.card_congr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w
    have hg : w.val.val.val ≠ g := fun h => w.val.property (Subtype.ext h)
    have hNoLeaf : ¬ IsLeafAt G w.val.val.val p :=
      fun h => w.val.val.property ⟨h, hg⟩
    exact ⟨⟨w.val.val.val, hg⟩, w.property.1, fun h =>
      hNoLeaf ((belowLeaf_isLeafAt_iff hLeaf _).mp h)⟩
  · intro w
    have hNoLeaf : ¬ IsLeafAt G w.val.val p := fun h => w.property.2
      ((belowLeaf_isLeafAt_iff hLeaf w.val).mpr h)
    let u : SecondZeroCoreVertices G g p := ⟨w.val.val, fun h => hNoLeaf h.1⟩
    let v : {v : SecondZeroCoreVertices G g p // v ≠ secondZeroCoreG G g p} :=
      ⟨u, fun h => w.val.property (congrArg Subtype.val h)⟩
    exact ⟨v, w.property.1, secondZeroCore_below_has_no_leaf_branch hLeaf v⟩
  · intro w
    exact Subtype.ext (Subtype.ext (Subtype.ext rfl))
  · intro w
    exact Subtype.ext (Subtype.ext rfl)

abbrev SecondZeroBelowVertices (G : SimpleGraph V) (g p : V) : Type _ :=
  {v : SecondZeroCoreVertices G g p // v ≠ secondZeroCoreG G g p}

def secondZeroBelowForget {g p : V} (w : SecondZeroBelowVertices G g p) : {v : V // v ≠ g} :=
  ⟨w.val.val, fun h => w.property (Subtype.ext h)⟩

theorem secondZeroBelowForget_injective {g p : V} :
    Function.Injective (secondZeroBelowForget (G := G) (g := g) (p := p)) :=
  fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun w : {v : V // v ≠ g} => w.val) h))

def secondZeroBelowInclude {g p : V} (w : {v : V // v ≠ g})
    (hw : w.val ∉ secondZeroLeaves G g p) : SecondZeroBelowVertices G g p :=
  ⟨⟨w.val, hw⟩, fun h => w.property (congrArg Subtype.val h)⟩

def secondZeroBelowHom {g p : V} :
    (belowLeaf (secondZeroCore G g p) (secondZeroCoreG G g p)) →g (belowLeaf G g) :=
  ⟨secondZeroBelowForget, fun h => h⟩

abbrev SecondZeroBelowNode {g p : V} (hLeaf : IsLeafAt G g p) : Type _ :=
  {v : SecondZeroBelowVertices G g p // v ≠ belowLeafRoot (secondZeroCoreG_leaf hLeaf)}

def secondZeroBelowForgetNode {g p : V} (hLeaf : IsLeafAt G g p)
    (w : SecondZeroBelowNode hLeaf) : {v : {x : V // x ≠ g} // v ≠ belowLeafRoot hLeaf} :=
  ⟨secondZeroBelowForget w.val, fun h => w.property (secondZeroBelowForget_injective h)⟩

theorem secondZeroBelowForgetNode_injective {g p : V} (hLeaf : IsLeafAt G g p) :
    Function.Injective (secondZeroBelowForgetNode hLeaf) :=
  fun _ _ h => Subtype.ext (secondZeroBelowForget_injective (congrArg Subtype.val h))

def secondZeroBelowIncludeNode {g p : V} (hLeaf : IsLeafAt G g p)
    (w : {v : {x : V // x ≠ g} // v ≠ belowLeafRoot hLeaf})
    (hw : w.val.val ∉ secondZeroLeaves G g p) : SecondZeroBelowNode hLeaf :=
  ⟨secondZeroBelowInclude w.val hw, fun h =>
    w.property (congrArg secondZeroBelowForget h)⟩

theorem secondZeroOriginalParent_kept {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (v : {w : {x : V // x ≠ g} // w ≠ belowLeafRoot hLeaf}) :
    (O.parent v).val ∉ secondZeroLeaves G g p := by
  intro h
  exact v.property (Subtype.ext (h.1.2 v.val.val (O.adjacent v).symm))

theorem secondZeroOriginalChild_kept {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (v w : {w : {x : V // x ≠ g} // w ≠ belowLeafRoot hLeaf})
    (hChild : O.parent v = w.val) : v.val.val ∉ secondZeroLeaves G g p := by
  intro h
  have hAdj : G.Adj v.val.val w.val.val := by rw [← hChild]; exact O.adjacent v
  exact w.property (Subtype.ext (h.1.2 w.val.val hAdj))

def secondZeroPrunedParent {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (v : SecondZeroBelowNode hLeaf) : SecondZeroBelowVertices G g p :=
  secondZeroBelowInclude (O.parent (secondZeroBelowForgetNode hLeaf v))
    (secondZeroOriginalParent_kept hLeaf O (secondZeroBelowForgetNode hLeaf v))

theorem secondZeroBelow_dist {g p : V} (hG : G.IsTree) (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (w : SecondZeroBelowVertices G g p) :
    (belowLeaf (secondZeroCore G g p) (secondZeroCoreG G g p)).dist w
      (belowLeafRoot (secondZeroCoreG_leaf hLeaf)) =
    (belowLeaf G g).dist (secondZeroBelowForget w) (belowLeafRoot hLeaf) := by
  let core := belowLeaf (secondZeroCore G g p) (secondZeroCoreG G g p)
  let pr := belowLeafRoot (secondZeroCoreG_leaf hLeaf)
  have hTree := belowLeaf_isTree (secondZeroCore_isTree hG g p) (secondZeroCoreG_leaf hLeaf)
  apply Nat.le_antisymm
  · suffices ∀ n : ℕ, ∀ v : SecondZeroBelowVertices G g p,
        (belowLeaf G g).dist (secondZeroBelowForget v) (belowLeafRoot hLeaf) = n →
        core.dist v pr ≤ n from this _ w rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hV
      by_cases he : v = pr
      · rw [he, SimpleGraph.dist_self]
        exact Nat.zero_le _
      · let x : SecondZeroBelowNode hLeaf := ⟨v, he⟩
        let q := secondZeroPrunedParent hLeaf O x
        have hOrig : (belowLeaf G g).dist (secondZeroBelowForget q) (belowLeafRoot hLeaf) + 1 = n :=
          (O.parentDistance (secondZeroBelowForgetNode hLeaf x)).trans hV
        have hLower := ih _ (by omega) q rfl
        have hAdj : core.Adj v q := O.adjacent (secondZeroBelowForgetNode hLeaf x)
        have hTri := hTree.connected.dist_triangle (u := v) (v := q) (w := pr)
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hAdj] at hTri
        change core.dist v pr ≤ 1 + core.dist q pr at hTri
        omega
  · exact secondZeroBelowHom.dist_le (hTree.connected w pr)

def secondZeroCoreOrientation {g p : V} (hG : G.IsTree) (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf)) :
    RootedOrientation (belowLeaf (secondZeroCore G g p) (secondZeroCoreG G g p))
      (belowLeafRoot (secondZeroCoreG_leaf hLeaf)) where
  parent := secondZeroPrunedParent hLeaf O
  adjacent v := O.adjacent (secondZeroBelowForgetNode hLeaf v)
  parentDistance v := by
    rw [secondZeroBelow_dist hG hLeaf O, secondZeroBelow_dist hG hLeaf O]
    exact O.parentDistance (secondZeroBelowForgetNode hLeaf v)

@[simp] theorem secondZeroCoreOrientation_parent {g p : V} (hG : G.IsTree) (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf)) (w : SecondZeroBelowNode hLeaf) :
    secondZeroBelowForget ((secondZeroCoreOrientation hG hLeaf O).parent w) =
      O.parent (secondZeroBelowForgetNode hLeaf w) := rfl

theorem secondZeroCoreOrientation_child_iff {g p : V} (hG : G.IsTree) (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf)) (u v : SecondZeroBelowNode hLeaf) :
    (secondZeroCoreOrientation hG hLeaf O).parent u = v.val ↔
      O.parent (secondZeroBelowForgetNode hLeaf u) = (secondZeroBelowForgetNode hLeaf v).val := by
  rw [← secondZeroBelowForget_injective.eq_iff]
  rfl

theorem secondZeroCoreOrientation_lift_child {g p : V} (hG : G.IsTree) (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf)) (v : SecondZeroBelowNode hLeaf)
    (u : {w : {x : V // x ≠ g} // w ≠ belowLeafRoot hLeaf})
    (hChild : O.parent u = (secondZeroBelowForgetNode hLeaf v).val) :
    ∃ u' : SecondZeroBelowNode hLeaf, secondZeroBelowForgetNode hLeaf u' = u ∧
      (secondZeroCoreOrientation hG hLeaf O).parent u' = v.val := by
  let u' := secondZeroBelowIncludeNode hLeaf u
    (secondZeroOriginalChild_kept hLeaf O u (secondZeroBelowForgetNode hLeaf v) hChild)
  exact ⟨u', rfl, (secondZeroCoreOrientation_child_iff hG hLeaf O u' v).mpr hChild⟩

theorem secondZeroCoreOrientation_internal {g p : V} (hG : G.IsTree) (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf)) (v : SecondZeroBelowNode hLeaf) :
    (secondZeroCoreOrientation hG hLeaf O).Internal v.val ↔
      O.Internal (secondZeroBelowForgetNode hLeaf v).val := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨secondZeroBelowForgetNode hLeaf u, (secondZeroCoreOrientation_child_iff hG hLeaf O u v).mp hu⟩
  · rintro ⟨u, hu⟩
    obtain ⟨u', _, hParent⟩ := secondZeroCoreOrientation_lift_child hG hLeaf O v u hu
    exact ⟨u', hParent⟩

theorem secondZeroCoreOrientation_fork_imp {g p : V} (hG : G.IsTree) (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf)) (v : SecondZeroBelowNode hLeaf) :
    (secondZeroCoreOrientation hG hLeaf O).Fork v.val →
      O.Fork (secondZeroBelowForgetNode hLeaf v).val := by
  rintro ⟨u, w, hNe, hu, hw, huInt, hwInt⟩
  exact ⟨secondZeroBelowForgetNode hLeaf u, secondZeroBelowForgetNode hLeaf w,
    fun h => hNe (secondZeroBelowForgetNode_injective hLeaf h),
    (secondZeroCoreOrientation_child_iff hG hLeaf O u v).mp hu,
    (secondZeroCoreOrientation_child_iff hG hLeaf O w v).mp hw,
    (secondZeroCoreOrientation_internal hG hLeaf O u).mp huInt,
    (secondZeroCoreOrientation_internal hG hLeaf O w).mp hwInt⟩

theorem secondZeroCoreOrientation_shallow_imp {g p : V} (hG : G.IsTree) (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf)) (v : SecondZeroBelowNode hLeaf) :
    (secondZeroCoreOrientation hG hLeaf O).ShallowAt v.val →
      O.ShallowAt (secondZeroBelowForgetNode hLeaf v).val := by
  rintro ⟨z, hz, hSiblings, hChildren⟩
  refine ⟨secondZeroBelowForgetNode hLeaf z, (secondZeroCoreOrientation_child_iff hG hLeaf O z v).mp hz,
    ?_, ?_⟩
  · intro w hw hNe hInt
    obtain ⟨w', hW, hParent⟩ := secondZeroCoreOrientation_lift_child hG hLeaf O v w hw
    have hNe' : w' ≠ z := fun h => hNe (hW.symm.trans (congrArg (secondZeroBelowForgetNode hLeaf) h))
    exact hSiblings w' hParent hNe' ((secondZeroCoreOrientation_internal hG hLeaf O w').mpr (hW.symm ▸ hInt))
  · intro w hw hInt
    obtain ⟨w', hW, hParent⟩ := secondZeroCoreOrientation_lift_child hG hLeaf O z w hw
    exact hChildren w' hParent ((secondZeroCoreOrientation_internal hG hLeaf O w').mpr (hW.symm ▸ hInt))

theorem secondZeroOriginalInternal_kept {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (u : {w : {x : V // x ≠ g} // w ≠ belowLeafRoot hLeaf}) (hu : O.Internal u.val) :
    u.val.val ∉ secondZeroLeaves G g p := by
  obtain ⟨w, hw⟩ := hu
  intro hLeafU
  have hAdj : G.Adj w.val.val u.val.val := by rw [← hw]; exact O.adjacent w
  exact w.property (Subtype.ext (hLeafU.1.2 w.val.val hAdj.symm))

def secondZeroCoreBranch {g p : V} (hG : G.IsTree) (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (u : O.Branch) (hu : O.Internal u.val.val) : (secondZeroCoreOrientation hG hLeaf O).Branch :=
  ⟨secondZeroBelowIncludeNode hLeaf u.val (secondZeroOriginalInternal_kept hLeaf O u.val hu),
    secondZeroBelowForget_injective u.property⟩

def secondZeroForgetBranch {g p : V} (hG : G.IsTree) (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (u : (secondZeroCoreOrientation hG hLeaf O).Branch) : O.Branch :=
  ⟨secondZeroBelowForgetNode hLeaf u.val, congrArg secondZeroBelowForget u.property⟩

theorem secondZeroForgetBranch_injective {g p : V} (hG : G.IsTree) (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf)) :
    Function.Injective (secondZeroForgetBranch hG hLeaf O) :=
  fun _ _ h => Subtype.ext (secondZeroBelowForgetNode_injective hLeaf (congrArg Subtype.val h))

@[simp] theorem secondZeroForgetBranch_core {g p : V} (hG : G.IsTree) (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf)) (u : O.Branch) (hu : O.Internal u.val.val) :
    secondZeroForgetBranch hG hLeaf O (secondZeroCoreBranch hG hLeaf O u hu) = u := rfl

theorem secondZeroCoreBranches_cover {g p : V} [Finite V] (hG : G.IsTree) (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (u v : O.Branch) (hu : O.Internal u.val.val) (hv : O.Internal v.val.val)
    (hOther : ∀ b : O.Branch, b ≠ u → b ≠ v → ¬ O.Internal b.val.val)
    (b : (secondZeroCoreOrientation hG hLeaf O).Branch) :
    b = secondZeroCoreBranch hG hLeaf O u hu ∨ b = secondZeroCoreBranch hG hLeaf O v hv := by
  classical
  let O' := secondZeroCoreOrientation hG hLeaf O
  have hTree := belowLeaf_isTree (secondZeroCore_isTree hG g p) (secondZeroCoreG_leaf hLeaf)
  have hNonleaf := secondZeroCore_below_has_no_leaf_branch hLeaf b.val.val
  have hI : O'.Internal b.val.val := by
    apply (O'.internal_iff_not_leafAt_parent hTree b.val).mpr
    rwa [b.property]
  let orig := secondZeroForgetBranch hG hLeaf O b
  have hOrig : O.Internal orig.val.val := (secondZeroCoreOrientation_internal hG hLeaf O b.val).mp hI
  by_cases h : orig = u
  · exact Or.inl (secondZeroForgetBranch_injective hG hLeaf O (h.trans
      (secondZeroForgetBranch_core hG hLeaf O u hu).symm))
  · have h' : orig = v := by by_contra hNe; exact hOther orig h hNe hOrig
    exact Or.inr (secondZeroForgetBranch_injective hG hLeaf O (h'.trans
      (secondZeroForgetBranch_core hG hLeaf O v hv).symm))

end HarmoniousTrees
