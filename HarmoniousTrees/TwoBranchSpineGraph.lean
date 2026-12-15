module

public import HarmoniousTrees.SpinePartition

@[expose] public section

/-!
The graph-level spine case of the two-branch integer labelling construction.
-/

namespace HarmoniousTrees

open RootedOrientation RootedChains

theorem rootedInteger_of_two_branch_spine {V : Type*} [Finite V] {G : SimpleGraph V}
    {g : V} (hG : G.IsTree) (O : RootedOrientation G g)
    (a b : O.Branch) (hab : a ≠ b) (hBranches : ∀ c : O.Branch, c = a ∨ c = b)
    (S : O.SpineBatchPartition a) {n : ℕ} (hn : 0 < n) (C : O.IndexedBranch b n) :
    ∃ label : V → ℤ, Function.Injective label ∧ IsRootedIntegerLabelling G g label ∧
      edgeSum label (O.edgeFromChild S.reserved.val).val = 0 := by
  classical
  let aShifts := spineShifts RootedChains.root start S.terminalLeafCount S.earlierLeafCounts
  let bShifts := C.shifts
  let p := spineParent RootedChains.root start S.earlierLeafCounts
  let s := output plus start bShifts
  have hBNonempty : bShifts ≠ [] := by
    intro he
    have h := C.shifts_length
    change bShifts.length = n at h
    simp [he] at h
    omega
  obtain ⟨first, rest, hCons⟩ : ∃ first rest, bShifts = first :: rest := by
    cases he : bShifts with
    | nil => exact (hBNonempty he).elim
    | cons x xs => exact ⟨x, xs, rfl⟩
  have hEarlier : EarlierParents [RootedChains.root] start (first :: rest) := hCons ▸ C.shifts_earlier
  obtain ⟨labA, labB, hAAdd, hBAdd, hJoin, hClose, hNodup, hPerm⟩ :=
    two_rooted_branches_spine_data S.terminalLeafCount S.earlierLeafCounts first rest hEarlier
  rw [← hCons] at hClose hNodup hPerm
  let ixA (w : O.BranchVertex a) := w.val.val
  let ixB (i : Fin (n + 1)) := (C.vertex i).val.val
  let A := S.entries.map (fun entry => (ixA entry.1, labA entry.2))
  let B := List.ofFn (fun i => (ixB i, labB (C.coeffAt i)))
  let R : List (V × ℤ) := (g, 0) :: (A ++ (B ++ [(ixA S.reserved, labB s)]))
  let AV := S.ordered.map ixA
  let BV := List.ofFn ixB
  have hAV : A.map Prod.fst ++ [ixA S.reserved] = AV := by
    unfold AV
    rw [← S.entries_vertices, List.map_append]
    simp [A, Function.comp_def]
  have hBV : B.map Prod.fst = BV := by simp [B, BV, Function.comp_def]
  have hAInj : Function.Injective ixA :=
    fun _ _ he => Subtype.ext (Subtype.ext he)
  have hBInj : Function.Injective ixB :=
    fun _ _ he => C.vertex.injective (Subtype.ext (Subtype.ext he))
  have hANodup : AV.Nodup := S.ordered_nodup.map hAInj
  have hBNodup : BV.Nodup := List.nodup_ofFn.mpr hBInj
  have hDisj : ∀ u ∈ AV, ∀ v ∈ BV, u ≠ v := by
    intro u hu v hv
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    intro he
    have hw : w.val = (C.vertex i).val := Subtype.ext he
    exact hab (w.property.symm.trans ((congrArg O.branchOf hw).trans (C.vertex i).property))
  have hAVRoot : g ∉ AV := by
    intro h
    obtain ⟨v, _, hv⟩ := List.mem_map.mp h
    exact v.val.property hv
  have hBVRoot : g ∉ BV := by
    intro h
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
    exact (C.vertex i).val.property hi
  have hMove : (R.map Prod.fst).Perm (g :: (AV ++ BV)) := by
    simp only [R, List.map_cons, List.map_append, List.map_nil, hBV]
    rw [← hAV, List.append_assoc]
    apply List.Perm.cons
    apply List.Perm.append_left
    simpa only [List.singleton_append] using List.perm_append_singleton (ixA S.reserved) BV
  have hKeys : (R.map Prod.fst).Nodup := by
    apply hMove.nodup_iff.mpr
    rw [List.nodup_cons, List.mem_append, List.nodup_append]
    exact ⟨fun h => h.elim hAVRoot hBVRoot, hANodup, hBNodup, hDisj⟩
  have hCover (v : V) : ∃ x : ℤ, (v, x) ∈ R := by
    suffices v ∈ R.map Prod.fst by
      obtain ⟨⟨u, x⟩, hu, huv⟩ := List.mem_map.mp this
      exact ⟨x, huv ▸ hu⟩
    apply hMove.mem_iff.mpr
    by_cases hv : v = g
    · exact List.mem_cons.mpr (Or.inl hv)
    apply List.mem_cons_of_mem
    rcases hBranches (O.branchOf ⟨v, hv⟩) with ha | hb
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨⟨v, hv⟩, ha⟩, S.ordered_covers _, rfl⟩)
    · obtain ⟨i, hi⟩ := C.vertex.surjective ⟨⟨v, hv⟩, hb⟩
      exact List.mem_append_right _ (List.mem_ofFn.mpr
        ⟨i, congrArg (fun w : O.BranchVertex b => w.val.val) hi⟩)
  let label (v : V) : ℤ := (hCover v).choose
  have hLabel {v : V} {x : ℤ} (h : (v, x) ∈ R) : label v = x :=
    congrArg Prod.snd (List.inj_on_of_nodup_map hKeys (hCover v).choose_spec h rfl)
  have hg : label g = 0 := hLabel List.mem_cons_self
  have hLabelA {w : O.BranchVertex a} {x : Coeff} (h : (w, x) ∈ S.entries) : label (ixA w) = labA x := by
    apply hLabel
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem h))
  have hLabelB (i : Fin (n + 1)) : label (ixB i) = labB (C.coeffAt i) := by
    apply hLabel
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_ofFn.mpr ⟨i, rfl⟩)))
  have hReserved : label (ixA S.reserved) = labB s := by
    apply hLabel
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ (by simp)))
  let eA (v : O.BranchVertex a) := O.edgeFromChild v.val
  let eB (i : Fin (n + 1)) := O.edgeFromChild (C.vertex i).val
  let AEdges := S.scheduledRows.map (fun row => eA row.child)
  let BEdges := List.ofFn (fun i : Fin n => eB i.succ)
  let edges := eA (S.spine 0) :: eB 0 :: (AEdges ++ (BEdges ++ [eA S.reserved]))
  have hEdges (e : G.edgeSet) : e ∈ edges := by
    obtain ⟨v, hv, _⟩ := O.edge_is_parent_edge hG e
    subst e
    rcases hBranches (O.branchOf v) with ha | hb
    · let w : O.BranchVertex a := ⟨v, ha⟩
      have hm := S.ordered_covers w
      rw [← S.entries_vertices, SpineBatchPartition.entries, List.map_cons, List.map_map, List.cons_append] at hm
      rcases List.mem_cons.mp hm with he | hm
      · exact List.mem_cons.mpr (Or.inl (congrArg eA he))
      · rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨row, hr, hh⟩ := List.mem_map.mp hm
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_append_left _ (List.mem_map.mpr ⟨row, hr, congrArg eA hh⟩)))
        · have he := List.mem_singleton.mp hm
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton.mpr (congrArg eA he)))))
    · obtain ⟨i, hi⟩ := C.vertex.surjective ⟨v, hb⟩
      have he : eB i = O.edgeFromChild v := congrArg (fun w : O.BranchVertex b => O.edgeFromChild w.val) hi
      rw [← he]
      refine Fin.cases ?_ (fun j => ?_) i
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))))
  have hEdgeA : edgeSum label (eA (S.spine 0)).val = labA RootedChains.root := by
    change label (ixA (S.spine 0)) + label (O.parent (S.spine 0).val) = _
    have hParent : O.parent (S.spine 0).val = g := by rw [S.spineRoot]; exact a.property
    rw [hParent, hg, add_zero]
    exact hLabelA List.mem_cons_self
  have hEdgeB : edgeSum label (eB 0).val = labB RootedChains.root := by
    change label (ixB 0) + label (O.parent (C.vertex 0).val) = _
    have hParent : O.parent (C.vertex 0).val = g := by rw [C.first]; exact b.property
    rw [hParent, hg, add_zero, hLabelB, C.coeffAt_root]
  have hEdgeReserved : edgeSum label (eA S.reserved).val = labB s + labA p := by
    change label (ixA S.reserved) + label (O.parent S.reserved.val) = _
    rw [S.reservedParent, hReserved, hLabelA S.terminal_parent_entry]
  have hAColours : AEdges.map (fun e => edgeSum label e.val) =
      colours Int.add (labA start) (aShifts.map labA) := by
    unfold AEdges
    rw [map_chain_colours plus Int.add _ hAAdd, ← S.scheduled_colours, List.map_map, List.map_map]
    apply List.map_congr_left
    intro row hr
    obtain ⟨hParent, hChild, hOld⟩ := S.scheduled_row_actual hr
    change label (ixA row.child) + label (O.parent row.child.val) = labA (plus row.label row.shift)
    rw [hParent, hLabelA hChild, hLabelA hOld, hAAdd]
  have hBColours : BEdges.map (fun e => edgeSum label e.val) =
      colours Int.add (labB start) (bShifts.map labB) := by
    unfold BEdges
    rw [map_chain_colours plus Int.add _ hBAdd]
    change _ = (colours plus start C.shifts).map labB
    rw [C.properColours_in_order, List.map_ofFn, List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    change label (ixB i.succ) + label (O.parent (C.vertex i.succ).val) =
      labB (plus (C.coeffAt i.succ) (C.coeffAt (C.parentIndex i)))
    rw [← C.parentVertex, hLabelB, hLabelB, hBAdd]
  have hColours : edges.map (fun e => edgeSum label e.val) =
      labA RootedChains.root :: labB RootedChains.root ::
        colours Int.add (labA start) (aShifts.map labA ++ (bShifts.map labB ++ [labA p])) := by
    simp only [edges, List.map_cons, List.map_append, List.map_nil, hEdgeA, hEdgeB,
      hAColours, hBColours, hEdgeReserved, chain_colours_append]
    rw [map_chain_output plus Int.add _ hAAdd _ _, hJoin,
      map_chain_output plus Int.add _ hBAdd _ _]
    rfl
  have hSortedA : A.map Prod.snd = (RootedChains.root :: labels plus start aShifts).map labA := by
    simpa only [A, List.map_map, Function.comp_def] using congrArg (List.map labA) S.entries_coefficients
  have hSortedB : B.map Prod.snd = (RootedChains.root :: labels plus start bShifts).map labB := by
    unfold B
    rw [List.map_ofFn]
    change List.ofFn (labB ∘ C.coeffAt) = C.coefficientRows.map labB
    rw [← List.map_ofFn, C.coefficients_in_order]
  have hLabels : (R.map Prod.fst).map label = 0 ::
      (RootedChains.root :: labels plus start aShifts).map labA ++
      (((RootedChains.root :: labels plus start bShifts) ++ [s]).map labB) := by
    have hMap : (R.map Prod.fst).map label = R.map Prod.snd := by
      rw [List.map_map]
      exact List.map_congr_left (fun _ h => hLabel h)
    rw [hMap]
    simp [R, hSortedA, hSortedB]
  obtain ⟨hInj, hRooted, _, _⟩ := rootedInteger_of_colour_permutation g label hg
    (R.map Prod.fst) edges (labA start) (fun v => by
      obtain ⟨x, hx⟩ := hCover v
      exact List.mem_map.mpr ⟨(v, x), hx, rfl⟩) hEdges
    (hLabels.symm ▸ hNodup) (by rw [hLabels, hColours]; exact hPerm)
  exact ⟨label, hInj, hRooted, hEdgeReserved.trans hClose⟩

theorem rootedInteger_of_no_fork_two_branches {V : Type*} [Finite V] {G : SimpleGraph V}
    {g : V} (hG : G.IsTree) (O : RootedOrientation G g)
    (a b : O.Branch) (hab : a ≠ b) (hBranches : ∀ c : O.Branch, c = a ∨ c = b)
    (ha : O.Internal (O.branchRoot a).val.val) (hb : O.Internal (O.branchRoot b).val.val)
    (hNoFork : ∀ w : O.BranchVertex a, ¬ O.Fork w.val.val) :
    ∃ label : V → ℤ, Function.Injective label ∧ IsRootedIntegerLabelling G g label ∧
      ∃ e ∈ G.edgeSet, edgeSum label e = 0 := by
  classical
  let : Fintype (O.BranchVertex a) := Fintype.ofFinite _
  let : Fintype (O.BranchVertex b) := Fintype.ofFinite _
  let S := O.spineBatchPartition a ha hNoFork
  obtain ⟨child, hChild⟩ := hb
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
  obtain ⟨label, hInj, hRooted, hZero⟩ :=
    rootedInteger_of_two_branch_spine hG O a b hab hBranches S (n := n) (by dsimp [n]; omega) C
  exact ⟨label, hInj, hRooted, _, (O.edgeFromChild S.reserved.val).property, hZero⟩

end HarmoniousTrees
