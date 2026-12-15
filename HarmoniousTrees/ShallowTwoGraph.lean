module

public import HarmoniousTrees.ShallowTwoAdapter
public import HarmoniousTrees.OppositeLeaves
public import HarmoniousTrees.BranchShapes
public import HarmoniousTrees.ManyBranches
public import HarmoniousTrees.ShallowOneAdapter
public import HarmoniousTrees.TwoBranchCore

@[expose] public section

/-! Construct the shallow two-child chart from the actual branches of a finite tree. -/

namespace HarmoniousTrees.RootedOrientation

variable {W : Type*} [Finite W] {H : SimpleGraph W} {p : W}

theorem shallow_two_outside_parent (hTree : H.IsTree) (O : RootedOrientation H p)
    (u v : O.Branch) (z : {x : W // x ≠ p})
    (hOther : ∀ b : O.Branch, b ≠ u → b ≠ v → ¬ O.Internal b.val.val)
    (hU : ∀ x : {x : W // x ≠ p}, O.parent x = u.val.val → x ≠ z → ¬O.Internal x.val)
    (hZ : ∀ x : {x : W // x ≠ p}, O.parent x = z.val → ¬O.Internal x.val)
    (w : {x : W // x ≠ p}) (hOutside : O.branchOf w ≠ v) :
    O.parent w = p ∨ O.parent w = u.val.val ∨ O.parent w = z.val := by
  classical
  have descend (d : ℕ) : ∀ w : {x : W // x ≠ p}, H.dist w.val p = d → O.branchOf w = u →
      O.parent w = p ∨ O.parent w = u.val.val ∨ O.parent w = z.val := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro w hd hUW
      by_cases hp : O.parent w = p
      · exact Or.inl hp
      let q : {x : W // x ≠ p} := ⟨O.parent w, hp⟩
      have hqBranch : O.branchOf q = u := (O.branchOf_parent w hp).trans hUW
      have hqDepth : H.dist q.val p < d := by
        have hd' := O.parentDistance w
        rw [hd] at hd'
        exact Nat.lt_of_succ_le hd'.le
      rcases ih (H.dist q.val p) hqDepth q rfl hqBranch with hq | hq | hq
      · let b : O.Branch := ⟨q, hq⟩
        have h : b = u := (O.branchOf_child b).symm.trans hqBranch
        exact Or.inr (Or.inl (congrArg (fun b : O.Branch => b.val.val) h))
      · by_cases he : q = z
        · exact Or.inr (Or.inr (congrArg Subtype.val he))
        · exact (hU q hq he ⟨w, rfl⟩).elim
      · exact (hZ q hq ⟨w, rfl⟩).elim
  by_cases hUW : O.branchOf w = u
  · exact descend _ w rfl hUW
  · let b := O.branchOf w
    have hLeaf : IsLeafAt H b.val.val p := by
      by_contra hNot
      apply hOther b hUW hOutside
      exact (O.internal_iff_not_leafAt_parent hTree b.val).mpr (by rwa [b.property])
    have he := congrArg Subtype.val (O.branch_vertex_eq_of_leafRoot b hLeaf ⟨w, rfl⟩)
    exact Or.inl ((congrArg O.parent he).trans b.property)

/-- Given a shallow branch at `u` and one other nontrivial branch at `v`, build the
chronological branch, the leaf lists, and their opposite-parent pairing. -/
theorem exists_shallowTwoChart (hTree : H.IsTree) (O : RootedOrientation H p)
    (u v : O.Branch) (huv : u ≠ v) (z : {x : W // x ≠ p}) (hz : O.parent z = u.val.val)
    (hv : O.Internal v.val.val)
    (hOther : ∀ b : O.Branch, b ≠ u → b ≠ v → ¬O.Internal b.val.val)
    (hU : ∀ x : {x : W // x ≠ p}, O.parent x = u.val.val → x ≠ z → ¬O.Internal x.val)
    (hZ : ∀ x : {x : W // x ≠ p}, O.parent x = z.val → ¬O.Internal x.val) :
    ∃ S : O.ShallowTwoChart, (∀ x, x ∈ S.vertexOrder) ∧ S.vertexOrder.Nodup := by
  classical
  let X := {x : W // x ≠ p}
  let : Fintype X := Fintype.ofFinite _
  let : Fintype (O.BranchVertex v) := Fintype.ofFinite _
  have hzU : z ≠ u.val := by
    have hAdj : H.Adj z.val u.val.val := by simpa only [hz] using O.adjacent z
    exact fun he => hAdj.ne (congrArg Subtype.val he)
  have hpU : p ≠ u.val.val := u.val.property.symm
  have hpZ : p ≠ z.val := z.property.symm
  have huZ : u.val.val ≠ z.val := fun he => hzU (Subtype.ext he.symm)
  have hzBranch : O.branchOf z = u := by
    have hn : O.parent z ≠ p := fun he => u.val.property (hz.symm.trans he)
    exact (O.branchOf_parent z hn).symm.trans (by
      have he : (⟨O.parent z, hn⟩ : X) = u.val := Subtype.ext hz
      rw [he, O.branchOf_child])
  have hSize : 1 < Fintype.card (O.BranchVertex v) := by
    obtain ⟨w, hw⟩ := hv
    have hwParent : O.parent w ≠ p := fun h => v.val.property (hw.symm.trans h)
    have hwBranch : O.branchOf w = v := (O.branchOf_parent w hwParent).symm.trans (by
      have he : (⟨O.parent w, hwParent⟩ : X) = v.val := Subtype.ext hw
      rw [he, O.branchOf_child])
    have hwNe : w ≠ v.val := fun h => hwParent ((congrArg O.parent h).trans v.property)
    exact Fintype.one_lt_card_iff_nontrivial.mpr
      ⟨⟨⟨w, hwBranch⟩, O.branchRoot v, fun h => hwNe (congrArg Subtype.val h)⟩⟩
  let n := Fintype.card (O.BranchVertex v) - 1
  have hn : 0 < n := by dsimp [n]; omega
  let C := O.indexedBranch v n (by dsimp [n]; omega)
  let allowed (x : X) := x ≠ u.val ∧ x ≠ z ∧ O.branchOf x ≠ v
  let set (q : W) := Finset.univ.filter (fun x : X => allowed x ∧ O.parent x = q)
  let leaves (q : W) := (set q).toList
  have hMem (q : W) (x : X) : x ∈ leaves q ↔ allowed x ∧ O.parent x = q := by
    simp [leaves, set]
  let pairs := oppositeLeafOrder (leaves p) (leaves u.val.val)
  let S : O.ShallowTwoChart :=
    { u := u.val, z := z, parent_u := u.property, parent_z := hz
      branch := v, n := n, positive := hn, C := C,
      b := (leaves z.val).length, k := pairs.k, m := pairs.m, atP := pairs.leftExtra,
      zLeaf := (leaves z.val).get, extraLeaf := pairs.extra,
      pairedP := pairs.pairLeft, pairedU := pairs.pairRight,
      parent_zLeaf := fun i => ((hMem _ _).mp (List.get_mem _ i)).2,
      parent_pairedP := fun i => ((hMem _ _).mp (pairs.pairLeft_mem i)).2,
      parent_pairedU := fun i => ((hMem _ _).mp (pairs.pairRight_mem i)).2,
      parent_extra := by
        intro i
        have hm := pairs.extra_mem i
        cases he : pairs.leftExtra
        · have hh : pairs.extra i ∈ leaves u.val.val := by simpa [he] using hm
          simpa only [he, Bool.false_eq_true, ↓reduceIte] using ((hMem _ _).mp hh).2
        · have hh : pairs.extra i ∈ leaves p := by simpa [he] using hm
          simpa only [he, ↓reduceIte] using ((hMem _ _).mp hh).2 }
  let VList := List.ofFn S.v
  let LeafList := leaves z.val ++ (leaves p ++ leaves u.val.val)
  let order := z :: (VList ++ u.val :: LeafList)
  have hPerm : S.vertexOrder.Perm order := by
    have hTail : (List.ofFn S.extraLeaf ++ S.pairOrder).Perm (leaves p ++ leaves u.val.val) := pairs.perm
    have h := List.Perm.append_left (leaves z.val) hTail
    have hZList : List.ofFn S.zLeaf = leaves z.val := List.ofFn_get _
    apply List.Perm.cons
    apply List.Perm.append_left
    apply List.Perm.cons
    simpa only [List.append_assoc, hZList, LeafList] using h
  have hVList (x : X) : x ∈ VList ↔ O.branchOf x = v := by
    constructor
    · intro h
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
      exact (C.vertex i).property
    · intro hx
      obtain ⟨i, hi⟩ := C.vertex.surjective ⟨x, hx⟩
      exact List.mem_ofFn.mpr ⟨i, congrArg Subtype.val hi⟩
  have hLeafList (x : X) : x ∈ LeafList ↔ allowed x ∧
      (O.parent x = p ∨ O.parent x = u.val.val ∨ O.parent x = z.val) := by
    simp only [LeafList, List.mem_append, hMem]
    tauto
  have hCover (x : X) : x ∈ order := by
    by_cases hzX : x = z
    · simp [order, hzX]
    by_cases huX : x = u.val
    · simp [order, huX]
    by_cases hvX : O.branchOf x = v
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ ((hVList x).mpr hvX))
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
      ((hLeafList x).mpr ⟨⟨huX, hzX, hvX⟩, shallow_two_outside_parent hTree O u v z hOther hU hZ x hvX⟩)))
  have hVNo : VList.Nodup := List.nodup_ofFn_ofInjective fun i j he =>
    C.vertex.injective (Subtype.ext he)
  have hLeafNo : LeafList.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Finset.nodup_toList _, ?_, ?_⟩
    · apply List.nodup_append.mpr
      refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_⟩
      rintro x hx _ hy rfl
      exact hpU (((hMem _ _).mp hx).2.symm.trans ((hMem _ _).mp hy).2)
    · rintro x hx _ hy rfl
      have hParent := ((hMem _ _).mp hx).2
      rcases List.mem_append.mp hy with h | h
      · exact hpZ (((hMem _ _).mp h).2.symm.trans hParent)
      · exact huZ (((hMem _ _).mp h).2.symm.trans hParent)
  have hOrderNo : order.Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_, List.nodup_append.mpr ⟨hVNo, ?_, ?_⟩⟩
    · intro h
      rcases List.mem_append.mp h with h | h
      · exact huv (hzBranch.symm.trans ((hVList z).mp h))
      · rcases List.mem_cons.mp h with he | he
        · exact hzU he
        · exact ((hLeafList z).mp he).1.2.1 rfl
    · exact List.nodup_cons.mpr ⟨fun h => ((hLeafList u.val).mp h).1.1 rfl, hLeafNo⟩
    · rintro x hx _ hy rfl
      have hb := (hVList x).mp hx
      rcases List.mem_cons.mp hy with h | h
      · rw [h, O.branchOf_child] at hb
        exact huv hb
      · exact ((hLeafList x).mp h).1.2.2 hb
  exact ⟨S, fun x => hPerm.mem_iff.mpr (hCover x), hPerm.nodup_iff.mpr hOrderNo⟩

end HarmoniousTrees.RootedOrientation

namespace HarmoniousTrees

open RootedOrientation

/-- The shallow case with two nontrivial branches at the neighbour of a leaf root. -/
theorem rootedInteger_of_shallow_two {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (u v : O.Branch) (huv : u ≠ v) (z : {x // x ≠ belowLeafRoot hLeaf})
    (hz : O.parent z = u.val.val) (hv : O.Internal v.val.val)
    (hOther : ∀ b : O.Branch, b ≠ u → b ≠ v → ¬O.Internal b.val.val)
    (hU : ∀ x, O.parent x = u.val.val → x ≠ z → ¬O.Internal x.val)
    (hZ : ∀ x, O.parent x = z.val → ¬O.Internal x.val) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label := by
  obtain ⟨S, hCover, hNo⟩ := O.exists_shallowTwoChart (belowLeaf_isTree hG hLeaf) u v huv z hz hv hOther hU hZ
  exact rootedInteger_of_shallow_two_chart hG hLeaf O S hCover hNo

/-- The sole outstanding rooted branch count is two immediately below a leaf root. -/
theorem rootedInteger_of_belowLeaf_two (hBelow : RootedBelowLeafCompletion 2) : RootedIntegerTheorem :=
  rootedInteger_of_two_core_cases rootedCoreCompletion_two hBelow

end HarmoniousTrees
