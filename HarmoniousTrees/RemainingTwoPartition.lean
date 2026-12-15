module

public import HarmoniousTrees.RemainingPartition

@[expose] public section

/-!
The spare leaves and the ordered descendant forest when both distinguished
branches have exactly two children.
-/

namespace HarmoniousTrees.RootedOrientation.RemainingSix

variable {V : Type*} {G : SimpleGraph V} {p : V} {O : RootedOrientation G p}
local notation "Node" => {v : V // v ≠ p}

/-- Exchange the two branches while keeping the same distinguished root. -/
def flip (Q : O.RemainingSix) : O.RemainingSix where
  left := Q.right
  right := Q.left
  branchesNe := Q.branchesNe.symm
  branchesCover := fun branch => (Q.branchesCover branch).symm
  a := Q.b
  b := Q.a
  c := Q.d
  d := Q.c
  aChild := Q.bChild
  bChild := Q.aChild
  cChild := Q.dChild
  dChild := Q.cChild
  otherAChildrenLeaves := Q.otherBChildrenLeaves
  otherBChildrenLeaves := Q.otherAChildrenLeaves

@[simp] theorem flip_aLeaves (Q : O.RemainingSix) [Finite V] :
    Q.flip.aLeaves = Q.bLeaves := rfl

@[simp] theorem flip_bLeaves (Q : O.RemainingSix) [Finite V] :
    Q.flip.bLeaves = Q.aLeaves := rfl

structure TwoEach (Q : O.RemainingSix) where
  extraU : O.BranchVertex Q.left
  extraV : O.BranchVertex Q.right
  extraUChild : O.ChildOf extraU Q.u
  extraVChild : O.ChildOf extraV Q.v
  extraUNeA : extraU ≠ Q.a
  extraVNeB : extraV ≠ Q.b
  extraULeaf : ¬ O.Internal extraU.val.val
  extraVLeaf : ¬ O.Internal extraV.val.val
  childrenU : ∀ w : Node, O.parent w = Q.u.val.val → w = Q.a.val ∨ w = extraU.val
  childrenV : ∀ w : Node, O.parent w = Q.v.val.val → w = Q.b.val ∨ w = extraV.val
  firstC : O.BranchVertex Q.left
  firstD : O.BranchVertex Q.right
  firstCChild : O.ChildOf firstC Q.c
  firstDChild : O.ChildOf firstD Q.d

namespace TwoEach

variable {Q : O.RemainingSix}

def flip (T : Q.TwoEach) : Q.flip.TwoEach where
  extraU := T.extraV
  extraV := T.extraU
  extraUChild := T.extraVChild
  extraVChild := T.extraUChild
  extraUNeA := T.extraVNeB
  extraVNeB := T.extraUNeA
  extraULeaf := T.extraVLeaf
  extraVLeaf := T.extraULeaf
  childrenU := T.childrenV
  childrenV := T.childrenU
  firstC := T.firstD
  firstD := T.firstC
  firstCChild := T.firstDChild
  firstDChild := T.firstCChild

def seeds (_ : Q.TwoEach) : List Node := [Q.d.val, Q.c.val]

def selected (T : Q.TwoEach) : List Node :=
  [T.extraU.val, T.extraV.val, T.firstC.val, T.firstD.val]

private theorem left_older (Q : O.RemainingSix) (w : O.BranchVertex Q.left)
    (hu : w.val ≠ Q.u.val) (ha : w.val ≠ Q.a.val) (hc : w.val ≠ Q.c.val)
    (hParent : O.parent w.val ≠ Q.a.val.val) : Q.Older w.val := by
  refine ⟨?_, fun h => hParent h.1, ?_⟩
  · simp [Q.special_mem, hu, ha, hc, Q.opposite_ne]
  · intro hb
    exact Q.branchesNe (w.property.symm.trans (O.child_branch_of Q.b hb.1))

private theorem right_older (Q : O.RemainingSix) (w : O.BranchVertex Q.right)
    (hv : w.val ≠ Q.v.val) (hb : w.val ≠ Q.b.val) (hd : w.val ≠ Q.d.val)
    (hParent : O.parent w.val ≠ Q.b.val.val) : Q.Older w.val := by
  refine ⟨?_, ?_, fun h => hParent h.1⟩
  · simp [Q.special_mem, hv, hb, hd, fun r l => (Q.opposite_ne l r).symm]
  · intro ha
    exact Q.branchesNe ((O.child_branch_of Q.a ha.1).symm.trans w.property)

private theorem extraU_older (T : Q.TwoEach) : Q.Older T.extraU.val := by
  have hExtra := childOf_rank T.extraUChild
  have hA : O.branchRank Q.u + 1 = O.branchRank Q.a := childOf_rank Q.aChild
  have hC := childOf_rank Q.cChild
  apply left_older Q
  · intro he
    have h := congrArg O.branchRank (show T.extraU = Q.u from Subtype.ext he)
    omega
  · exact fun he => T.extraUNeA (Subtype.ext he)
  · intro he
    have h := congrArg O.branchRank (show T.extraU = Q.c from Subtype.ext he)
    omega
  · intro he
    have hParent : Q.u.val.val = Q.a.val.val := T.extraUChild.symm.trans he
    have h := congrArg O.branchRank (show Q.u = Q.a from Subtype.ext (Subtype.ext hParent))
    omega

private theorem extraV_older (T : Q.TwoEach) : Q.Older T.extraV.val := by
  have hExtra := childOf_rank T.extraVChild
  have hB : O.branchRank Q.v + 1 = O.branchRank Q.b := childOf_rank Q.bChild
  have hD := childOf_rank Q.dChild
  apply right_older Q
  · intro he
    have h := congrArg O.branchRank (show T.extraV = Q.v from Subtype.ext he)
    omega
  · exact fun he => T.extraVNeB (Subtype.ext he)
  · intro he
    have h := congrArg O.branchRank (show T.extraV = Q.d from Subtype.ext he)
    omega
  · intro he
    have hParent : Q.v.val.val = Q.b.val.val := T.extraVChild.symm.trans he
    have h := congrArg O.branchRank (show Q.v = Q.b from Subtype.ext (Subtype.ext hParent))
    omega

private theorem firstC_older (T : Q.TwoEach) : Q.Older T.firstC.val := by
  have hFirst := childOf_rank T.firstCChild
  have hA : O.branchRank Q.u + 1 = O.branchRank Q.a := childOf_rank Q.aChild
  have hC := childOf_rank Q.cChild
  apply left_older Q
  · intro he
    have h := congrArg O.branchRank (show T.firstC = Q.u from Subtype.ext he)
    omega
  · intro he
    have h := congrArg O.branchRank (show T.firstC = Q.a from Subtype.ext he)
    omega
  · intro he
    have h := congrArg O.branchRank (show T.firstC = Q.c from Subtype.ext he)
    omega
  · intro he
    have hParent : Q.c.val.val = Q.a.val.val := T.firstCChild.symm.trans he
    have h := congrArg O.branchRank (show Q.c = Q.a from Subtype.ext (Subtype.ext hParent))
    omega

private theorem firstD_older (T : Q.TwoEach) : Q.Older T.firstD.val := by
  have hFirst := childOf_rank T.firstDChild
  have hB : O.branchRank Q.v + 1 = O.branchRank Q.b := childOf_rank Q.bChild
  have hD := childOf_rank Q.dChild
  apply right_older Q
  · intro he
    have h := congrArg O.branchRank (show T.firstD = Q.v from Subtype.ext he)
    omega
  · intro he
    have h := congrArg O.branchRank (show T.firstD = Q.b from Subtype.ext he)
    omega
  · intro he
    have h := congrArg O.branchRank (show T.firstD = Q.d from Subtype.ext he)
    omega
  · intro he
    have hParent : Q.d.val.val = Q.b.val.val := T.firstDChild.symm.trans he
    have h := congrArg O.branchRank (show Q.d = Q.b from Subtype.ext (Subtype.ext hParent))
    omega

theorem selected_mem_older (T : Q.TwoEach) {w : Node} (hw : w ∈ T.selected) : Q.Older w := by
  simp only [selected, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact T.extraU_older
  · exact T.extraV_older
  · exact T.firstC_older
  · exact T.firstD_older

theorem selected_nodup (T : Q.TwoEach) : T.selected.Nodup := by
  have hUC : T.extraU.val ≠ T.firstC.val := by
    intro he
    have h : Q.u.val.val = Q.c.val.val :=
      T.extraUChild.symm.trans ((congrArg O.parent he).trans T.firstCChild)
    have hEq : Q.u = Q.c := Subtype.ext (Subtype.ext h)
    have hA : O.branchRank Q.u + 1 = O.branchRank Q.a := childOf_rank Q.aChild
    have hC := childOf_rank Q.cChild
    rw [hEq] at hA
    omega
  have hVD : T.extraV.val ≠ T.firstD.val := by
    intro he
    have h : Q.v.val.val = Q.d.val.val :=
      T.extraVChild.symm.trans ((congrArg O.parent he).trans T.firstDChild)
    have hEq : Q.v = Q.d := Subtype.ext (Subtype.ext h)
    have hB : O.branchRank Q.v + 1 = O.branchRank Q.b := childOf_rank Q.bChild
    have hD := childOf_rank Q.dChild
    rw [hEq] at hB
    omega
  simp [selected, List.nodup_cons, Q.opposite_ne, fun r l => (Q.opposite_ne l r).symm, hUC, hVD]

noncomputable def continuation (T : Q.TwoEach) [Finite V] : List Node := by
  classical
  exact Q.older.filter (fun w => w ∉ T.selected)

theorem continuation_mem (T : Q.TwoEach) [Finite V] (w : Node) :
    w ∈ T.continuation ↔ Q.Older w ∧ w ∉ T.selected := by
  classical
  simp [continuation, Q.older_mem]

theorem continuation_nodup (T : Q.TwoEach) [Finite V] : T.continuation.Nodup :=
  Q.older_nodup.sublist List.filter_sublist

theorem continuation_depth_order (T : Q.TwoEach) [Finite V] :
    T.continuation.Pairwise (fun u v => G.dist u.val p ≤ G.dist v.val p) :=
  Q.older_depth_order.sublist List.filter_sublist

noncomputable def order (T : Q.TwoEach) [Finite V] : List Node :=
  T.firstC.val :: T.firstD.val :: T.continuation

def prior (T : Q.TwoEach) : List Node :=
  T.seeds ++ [T.firstC.val, T.firstD.val]

theorem continuation_parent (T : Q.TwoEach) [Finite V] {w : Node} (hw : w ∈ T.continuation) :
    ∃ parent : Node, O.parent w = parent.val ∧ (parent ∈ T.prior ∨ parent ∈ T.continuation) := by
  classical
  obtain ⟨hOlder, hNotSelected⟩ := (T.continuation_mem w).mp hw
  have hNotU : O.parent w ≠ Q.u.val.val := by
    intro he
    rcases T.childrenU w he with ha | hu
    · exact hOlder.1 ((Q.special_mem w).mpr (Or.inr (Or.inl ha)))
    · exact hNotSelected (by simp [selected, hu])
  have hNotV : O.parent w ≠ Q.v.val.val := by
    intro he
    rcases T.childrenV w he with hb | hv
    · exact hOlder.1 ((Q.special_mem w).mpr (Or.inr (Or.inr (Or.inl hb))))
    · exact hNotSelected (by simp [selected, hv])
  obtain ⟨parent, hp, hSeed | hRem⟩ := Q.older_parent_of_parent_ne_u w hOlder hNotU
  · refine ⟨parent, hp, Or.inl ?_⟩
    simp only [RemainingSix.seeds, List.mem_cons, List.not_mem_nil, or_false] at hSeed
    rcases hSeed with hv | hd | hc
    · exact (hNotV (hp.trans (congrArg Subtype.val hv))).elim
    · simp [prior, seeds, hd]
    · simp [prior, seeds, hc]
  · refine ⟨parent, hp, ?_⟩
    by_cases hParentSelected : parent ∈ T.selected
    · left
      simp only [selected, List.mem_cons, List.not_mem_nil, or_false] at hParentSelected
      rcases hParentSelected with rfl | rfl | hc | hd
      · exact (T.extraULeaf ⟨w, hp⟩).elim
      · exact (T.extraVLeaf ⟨w, hp⟩).elim
      · simp [prior, hc]
      · simp [prior, hd]
    · exact Or.inr ((T.continuation_mem parent).mpr ⟨hRem, hParentSelected⟩)

theorem parent_index (T : Q.TwoEach) [Finite V] (i : Fin T.order.length) :
    ∃ j : Fin (T.seeds ++ T.order).length, j.val < T.seeds.length + i.val ∧
      O.parent (T.order.get i) = ((T.seeds ++ T.order).get j).val := by
  revert i
  unfold order
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact ⟨⟨1, by simp [seeds]⟩, by change 1 < 2; decide, T.firstCChild⟩
  · refine Fin.cases ?_ (fun i => ?_) i
    · exact ⟨⟨0, by simp [seeds]⟩, by change 0 < 3; decide, T.firstDChild⟩
    · obtain ⟨j, hj, he⟩ := parent_index_of_depth_order (seeds := T.prior)
        T.continuation_depth_order (fun _ hw => T.continuation_parent hw) i
      refine ⟨j, ?_, he⟩
      simpa [prior, seeds, Fin.val_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hj

noncomputable def vertices (T : Q.TwoEach) [Finite V] : List Node :=
  Q.special ++ (T.selected ++ (T.continuation ++ (Q.aLeaves ++ Q.bLeaves)))

theorem vertices_split (T : Q.TwoEach) [Finite V] :
    T.vertices = Q.special ++ (T.extraU.val :: T.extraV.val ::
      (T.order ++ (Q.aLeaves ++ Q.bLeaves))) := by rfl

theorem vertices_mem (T : Q.TwoEach) [Finite V] (w : Node) : w ∈ T.vertices := by
  classical
  simp only [vertices, List.mem_append, T.continuation_mem, Q.aLeaves_mem, Q.bLeaves_mem, Older]
  tauto

theorem vertices_nodup (T : Q.TwoEach) [Finite V] : T.vertices.Nodup := by
  have hLeaves : (Q.aLeaves ++ Q.bLeaves).Nodup :=
    Q.aLeaves_nodup.append Q.bLeaves_nodup (List.disjoint_left.mpr (fun {w} hA hB =>
      Q.aleaf_not_bleaf ((Q.aLeaves_mem w).mp hA) ((Q.bLeaves_mem w).mp hB)))
  have hNoLeaves (w : Node) (hw : Q.Older w) : w ∉ Q.aLeaves ++ Q.bLeaves := by
    simpa only [List.mem_append, Q.aLeaves_mem, Q.bLeaves_mem, not_or] using hw.2
  refine Q.special_nodup.append
    (T.selected_nodup.append (T.continuation_nodup.append hLeaves ?_) ?_) ?_
  · exact List.disjoint_left.mpr (fun {w} hRest => hNoLeaves w ((T.continuation_mem w).mp hRest).1)
  · apply List.disjoint_left.mpr
    intro w hFour hRest
    rcases List.mem_append.mp hRest with hTail | hLeaf
    · exact ((T.continuation_mem w).mp hTail).2 hFour
    · exact hNoLeaves w (T.selected_mem_older hFour) hLeaf
  · apply List.disjoint_left.mpr
    intro w hSpecial hOther
    rcases List.mem_append.mp hOther with hFour | hRest
    · exact (T.selected_mem_older hFour).1 hSpecial
    · rcases List.mem_append.mp hRest with hTail | hLeaf
      · exact ((T.continuation_mem w).mp hTail).1.1 hSpecial
      · rcases List.mem_append.mp hLeaf with ha | hb
        · exact Q.aleaf_not_special ((Q.aLeaves_mem w).mp ha) hSpecial
        · exact Q.bleaf_not_special ((Q.bLeaves_mem w).mp hb) hSpecial

end TwoEach

end HarmoniousTrees.RootedOrientation.RemainingSix
