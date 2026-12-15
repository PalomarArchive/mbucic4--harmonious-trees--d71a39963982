module

public import HarmoniousTrees.Compact.OrdinaryOrientation
public import HarmoniousTrees.Compact.PlaceCounts

@[expose] public section

/-! The branches at one positive layer are disjoint and their root can
support a closing gadget. -/

namespace HarmoniousTrees.Compact.ParentDepth

variable {V : Type*} [Fintype V] [DecidableEq V] (P : ParentDepth V)

theorem descendant_avoids_trunk {D : Finset V}
    (hClosed : ∀ u ∈ D, 0 < P.depth u → P.parent u ∈ D)
    {v w : V} (hv : v ∉ D) (hw : w ∈ P.descendantSet v) : w ∉ D := by
  classical
  intro h
  obtain ⟨j,hj,he⟩ := P.mem_segment.mp (Finset.mem_filter.mp hw).2
  exact hv (he ▸ P.ancestor_closed hClosed h hj)

theorem bounded_layer_branches {D : Finset V} (hg : P.root ∈ D)
    (hClosed : ∀ u ∈ D, 0 < P.depth u → P.parent u ∈ D)
    (roots : Finset V) {i K : ℕ} (hi : 0 < i) (hRoots : ∀ v ∈ roots, P.layer hg v = i)
    (hSize : 2*Fintype.card V ≤ (K+1)*roots.card) :
    ∃ retained : Finset V, retained ⊆ roots ∧ roots.card ≤ 2*retained.card ∧
      (∀ v ∈ retained, (P.descendantSet v).card ≤ K) ∧
      (retained : Set V).PairwiseDisjoint P.descendantSet := by
  let retained := roots.filter (fun v => (P.descendantSet v).card ≤ K)
  have hDis : (roots : Set V).PairwiseDisjoint P.descendantSet :=
    fun v hv w hw hne => P.pos_layer_branches_disjoint hg hClosed hi (hRoots v hv) (hRoots w hw) hne
  refine ⟨retained,Finset.filter_subset _ _,card_small_pieces roots P.descendantSet K hDis hSize,
    fun _ hv => (Finset.mem_filter.mp hv).2,?_⟩
  intro v hv w hw hne
  exact hDis (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hw).1 hne

variable {T : SimpleGraph V} {g : V}

theorem child_of_other_neighbour (hT : T.IsTree) (O : RootedOrientation T g)
    {v : {u : V // u ≠ g}} {w : V} (hAdj : T.Adj v.val w) (hNotParent : w ≠ O.parent v) :
    ∃ u : {u : V // u ≠ g}, u.val = w ∧ O.parent u = v.val := by
  let e : T.edgeSet := ⟨s(v.val,w),hAdj⟩
  obtain ⟨u,hu⟩ := (O.edgeEquiv hT).surjective e
  have hEq : s(u.val,O.parent u) = s(v.val,w) := congrArg Subtype.val hu
  rcases (Sym2.mk_eq_mk_iff (p := (u.val,O.parent u)) (q := (v.val,w))).mp hEq with h | h
  · have he : u = v := Subtype.ext (congrArg Prod.fst h)
    have hw := congrArg Prod.snd h
    subst u
    exact (hNotParent hw.symm).elim
  · exact ⟨u,congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem nonroot_nonleaf_has_child (hT : T.IsTree) (O : RootedOrientation T g)
    (v : {u : V // u ≠ g}) (hv : v.val ∈ skeletonVertices T) :
    ∃ u : {u : V // u ≠ g}, O.parent u = v.val := by
  have hHas : ∃ w, T.Adj v.val w ∧ w ≠ O.parent v := by
    by_contra! h
    apply hv
    intro a ha b hb
    exact (h a ha).trans (h b hb).symm
  obtain ⟨w,hw,hNot⟩ := hHas
  obtain ⟨u,_,hu⟩ := child_of_other_neighbour hT O hw hNot
  exact ⟨u,hu⟩

end HarmoniousTrees.Compact.ParentDepth
