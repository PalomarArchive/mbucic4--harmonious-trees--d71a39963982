module

public import HarmoniousTrees.RemainingTwoGraph
public import HarmoniousTrees.RemainingTwoPartition

@[expose] public section

namespace HarmoniousTrees

open RootedOrientation

private theorem rootedInteger_of_remaining_two_oriented {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (Q : O.RemainingSix) (T : Q.TwoEach) (hOrder : Q.bLeaves.length ≤ Q.aLeaves.length) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label ∧ label p = 0 := by
  classical
  let index (i : Fin T.order.length) := (T.parent_index i).choose
  let F : O.OrderedForest T.seeds T.order :=
    ⟨fun i => (index i).val, fun i => (T.parent_index i).choose_spec.1,
      fun i => (T.parent_index i).choose_spec.2⟩
  obtain ⟨plan, hSlots⟩ := F.two_seed_slots (d := Q.d.val) (c := Q.c.val)
    (x := T.firstC.val) (y := T.firstD.val) (Q.opposite_ne Q.c Q.d).symm
    (Q.opposite_ne T.firstC Q.d).symm T.firstCChild T.firstDChild
  let name : Fin 8 → {w : {x : V // x ≠ g} // w ≠ belowLeafRoot hLeaf} :=
    ![Q.u.val, Q.a.val, Q.b.val, Q.v.val, Q.c.val, Q.d.val, T.extraU.val, T.extraV.val]
  have hHead : ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).Perm [0, 3, 1, 6, 2, 7, 4, 5] := by decide
  have hHead' : (Q.special ++ [T.extraU.val, T.extraV.val]).Perm
      ([Q.u.val, Q.v.val, Q.a.val, T.extraU.val, Q.b.val, T.extraV.val] ++ [Q.c.val, Q.d.val]) := by
    simpa [name, RemainingSix.special] using hHead.map name
  have hPerm : T.vertices.Perm ([Q.u.val, Q.v.val] ++
      (([Q.a.val, T.extraU.val, Q.b.val, T.extraV.val] ++ (Q.aLeaves ++ Q.bLeaves)) ++
        ([Q.c.val, Q.d.val] ++ T.order))) := by
    have h₁ := hHead'.append_right (T.order ++ (Q.aLeaves ++ Q.bLeaves))
    have h₂ := (List.perm_append_comm (l₁ := [Q.c.val, Q.d.val] ++ T.order)
      (l₂ := Q.aLeaves ++ Q.bLeaves)).append_left
        [Q.u.val, Q.v.val, Q.a.val, T.extraU.val, Q.b.val, T.extraV.val]
    rw [T.vertices_split]
    simp only [List.cons_append, List.nil_append, List.append_assoc] at h₁ h₂ ⊢
    exact h₁.trans h₂
  exact rootedInteger_of_remaining_two_chart hG hLeaf O Q.u.val Q.v.val Q.a.val Q.b.val Q.c.val Q.d.val
    T.extraU.val T.extraV.val T.order Q.aLeaves Q.bLeaves F plan hSlots
    Q.parent_u Q.parent_v Q.parent_a Q.parent_b Q.parent_c Q.parent_d
    T.extraUChild T.extraVChild (fun w hw => ((Q.aLeaves_mem w).mp hw).1)
    (fun w hw => ((Q.bLeaves_mem w).mp hw).1) hOrder (hPerm.nodup_iff.mp T.vertices_nodup)
    (fun w => hPerm.mem_iff.mp (T.vertices_mem w))

theorem rootedInteger_of_remaining_two_children {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (Q : O.RemainingSix) (T : Q.TwoEach) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label ∧ label p = 0 := by
  by_cases h : Q.bLeaves.length ≤ Q.aLeaves.length
  · exact rootedInteger_of_remaining_two_oriented hG hLeaf O Q T h
  · exact rootedInteger_of_remaining_two_oriented hG hLeaf O Q.flip T.flip
      (by simpa only [Q.flip_aLeaves, Q.flip_bLeaves] using (le_of_lt (lt_of_not_ge h)))

end HarmoniousTrees
