module

public import HarmoniousTrees.DeepestForkParts
public import HarmoniousTrees.DeepestForkRows
public import HarmoniousTrees.DeepestForkColourBlocks

@[expose] public section

/-!
The scheduled forms give a rooted integer labelling of the actual graph in the
deepest-fork case.
-/

namespace HarmoniousTrees

open RootedOrientation RootedChains SpineRows

private theorem ofFn_val_eq_range (n : ℕ) : List.ofFn (fun i : Fin n => i.val) = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_ofFn, List.getElem_range]

set_option maxHeartbeats 1200000 in
theorem rootedInteger_of_two_branches_deepest_fork {V : Type*} [Finite V] {G : SimpleGraph V}
    {g : V} (hG : G.IsTree) (O : RootedOrientation G g)
    (a b : O.Branch) (hab : a ≠ b) (hBranches : ∀ c : O.Branch, c = a ∨ c = b)
    (D : O.DeepestForkChart a) (S : D.Schedules) {n : ℕ} (hn : 0 < n) (C : O.IndexedBranch b n) :
    ∃ label : V → ℤ, Function.Injective label ∧ IsRootedIntegerLabelling G g label ∧
      edgeSum label (O.edgeFromChild D.u.val).val = 0 := by
  classical
  let as := S.retainedShifts
  let zs := S.belowZ.shifts
  let vs := S.belowV.shifts
  let cs := C.shifts
  let p := S.pCoefficient
  let k := S.residual.length
  let t := output plus start as
  let x := output plus start zs
  let z := output plus start vs
  let s := output plus start cs
  let w := forkLeaf x z k
  obtain ⟨base, hNodup, hPerm⟩ := S.deepestFork_schedule_certificate C hn
  let old (u : Coeff) := evaluateFork base (forkScale s.2 (oldLift u))
  let mid (u : ForkForm) := evaluateFork base (forkInOld t p (forkScale s.2 u))
  let final (u : Coeff) := evaluateFork base (forkInOld t p (forkFinal w s u))
  let fromZ (u : Coeff) := mid (forkFirst u)
  let fromV (u : Coeff) := mid (forkSecond x u)
  let pa (v : O.BranchVertex a) := v.val.val
  let pb (i : Fin (n + 1)) := (C.vertex i).val.val
  let ar := S.retainedEntries.map (fun entry => (pa entry.1, old entry.2))
  let sp := [(pa D.u, mid forkU), (pa D.z, mid forkZ), (pa D.v, mid forkV)]
  let zr := List.ofFn (fun i : Fin S.zCount =>
    (pa (S.belowZ.vertex i.succ).val, fromZ (S.belowZ.coeffAt i.succ)))
  let vr := List.ofFn (fun i : Fin S.vCount =>
    (pa (S.belowV.vertex i.succ).val, fromV (S.belowV.coeffAt i.succ)))
  let lr := List.ofFn (fun i : Fin k => (pa (S.residual.get i), mid (forkLeaf x z i.val)))
  let br := List.ofFn (fun i => (pb i, final (C.coeffAt i)))
  let all : List (V × ℤ) := (g, 0) :: (ar ++ (sp ++ (zr ++ (vr ++ (lr ++ br)))))
  let av := S.branchVertices.map pa
  let bv := List.ofFn pb
  have hAr : ar.map Prod.fst = S.retainedVertices.map pa := by
    simpa only [ar, List.map_map, Function.comp_def] using
      congrArg (List.map pa) S.retainedEntries_cover
  have hZr : zr.map Prod.fst = S.properZVertices.map pa := by
    simp only [zr, DeepestForkChart.Schedules.properZVertices,
      ParentRegion.Indexed.properVertices, List.map_ofFn, Function.comp_def]
  have hVr : vr.map Prod.fst = S.properVVertices.map pa := by
    simp only [vr, DeepestForkChart.Schedules.properVVertices,
      ParentRegion.Indexed.properVertices, List.map_ofFn, Function.comp_def]
  have hLr : lr.map Prod.fst = S.residual.map pa := by
    simpa only [lr, List.map_ofFn, Function.comp_def] using
      congrArg (List.map pa) (List.ofFn_get S.residual)
  have hAllKeys : all.map Prod.fst = g :: (av ++ bv) := by
    simp only [all, av, bv, DeepestForkChart.Schedules.branchVertices,
      DeepestForkChart.Schedules.specialVertices, List.map_append, List.map_cons,
      List.map_ofFn, Function.comp_def, hAr, hZr, hVr, hLr, sp, br,
      List.append_assoc, List.cons_append, List.nil_append]
  have hAVnodup : av.Nodup := S.branchVertices_nodup.map (fun _ _ h => Subtype.ext (Subtype.ext h))
  have hBVnodup : bv.Nodup := List.nodup_ofFn.mpr
    (fun _ _ h => C.vertex.injective (Subtype.ext (Subtype.ext h)))
  have hABdisjoint : ∀ u ∈ av, ∀ v ∈ bv, u ≠ v := by
    intro u hu v hv
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    intro he
    have hvEq : j.val = (C.vertex i).val := Subtype.ext he
    exact hab (j.property.symm.trans ((congrArg O.branchOf hvEq).trans (C.vertex i).property))
  have hGAv : g ∉ av := by
    intro h
    obtain ⟨v, _, hv⟩ := List.mem_map.mp h
    exact v.val.property hv
  have hGBv : g ∉ bv := by
    intro h
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
    exact (C.vertex i).val.property hi
  have hKeys : (all.map Prod.fst).Nodup := by
    rw [hAllKeys, List.nodup_cons, List.mem_append, List.nodup_append]
    exact ⟨fun h => h.elim hGAv hGBv, hAVnodup, hBVnodup, hABdisjoint⟩
  have hCoverKeys (v : V) : v ∈ all.map Prod.fst := by
    rw [hAllKeys]
    by_cases hv : v = g
    · exact List.mem_cons.mpr (Or.inl hv)
    apply List.mem_cons_of_mem
    rcases hBranches (O.branchOf ⟨v, hv⟩) with ha | hb
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨⟨v, hv⟩, ha⟩, S.branchVertices_mem _, rfl⟩)
    · obtain ⟨i, hi⟩ := C.vertex.surjective ⟨⟨v, hv⟩, hb⟩
      exact List.mem_append_right _ (List.mem_ofFn.mpr
        ⟨i, congrArg (fun w : O.BranchVertex b => w.val.val) hi⟩)
  have hCover (v : V) : ∃ x : ℤ, (v, x) ∈ all := by
    obtain ⟨⟨u, x⟩, hu, huv⟩ := List.mem_map.mp (hCoverKeys v)
    exact ⟨x, huv ▸ hu⟩
  let label (v : V) : ℤ := (hCover v).choose
  have hLabel {v : V} {x : ℤ} (h : (v, x) ∈ all) : label v = x :=
    congrArg Prod.snd (List.inj_on_of_nodup_map hKeys (hCover v).choose_spec h rfl)
  have hg : label g = 0 := hLabel List.mem_cons_self
  have hLabelA {v : O.BranchVertex a} {c : Coeff} (h : (v, c) ∈ S.retainedEntries) :
      label (pa v) = old c := by
    apply hLabel
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem h))
  have hLabelSp {v : O.BranchVertex a} {value : ℤ} (h : (pa v, value) ∈ sp) : label (pa v) = value := by
    apply hLabel
    simp only [all, List.mem_cons, List.mem_append]
    tauto
  have hLabelZ (i : Fin (S.zCount + 1)) : label (pa (S.belowZ.vertex i).val) = fromZ (S.belowZ.coeffAt i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [S.belowZ.first, S.belowZ.coeffAt_root]
      change label (pa D.z) = fromZ RootedChains.root
      simpa only [fromZ, forkFirst_root] using
        (hLabelSp (v := D.z) (value := mid forkZ) (by simp [sp]))
    · apply hLabel
      have h : (pa (S.belowZ.vertex j.succ).val, fromZ (S.belowZ.coeffAt j.succ)) ∈ zr :=
        List.mem_ofFn.mpr ⟨j, rfl⟩
      simp only [all, List.mem_cons, List.mem_append]
      tauto
  have hLabelV (i : Fin (S.vCount + 1)) : label (pa (S.belowV.vertex i).val) = fromV (S.belowV.coeffAt i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [S.belowV.first, S.belowV.coeffAt_root]
      change label (pa D.v) = fromV RootedChains.root
      simpa only [fromV, forkSecond_root] using
        (hLabelSp (v := D.v) (value := mid forkV) (by simp [sp]))
    · apply hLabel
      have h : (pa (S.belowV.vertex j.succ).val, fromV (S.belowV.coeffAt j.succ)) ∈ vr :=
        List.mem_ofFn.mpr ⟨j, rfl⟩
      simp only [all, List.mem_cons, List.mem_append]
      tauto
  have hLabelL (i : Fin k) : label (pa (S.residual.get i)) = mid (forkLeaf x z i.val) := by
    apply hLabel
    have h : (pa (S.residual.get i), mid (forkLeaf x z i.val)) ∈ lr := List.mem_ofFn.mpr ⟨i, rfl⟩
    simp only [all, List.mem_cons, List.mem_append]
    tauto
  have hLabelB (i : Fin (n + 1)) : label (pb i) = final (C.coeffAt i) := by
    apply hLabel
    have h : (pb i, final (C.coeffAt i)) ∈ br := List.mem_ofFn.mpr ⟨i, rfl⟩
    simp only [all, List.mem_cons, List.mem_append]
    tauto
  let eA (v : O.BranchVertex a) := O.edgeFromChild v.val
  let eB (i : Fin (n + 1)) := O.edgeFromChild (C.vertex i).val
  let aEdges := S.retainedRows.map (fun row => eA row.child)
  let zEdges := List.ofFn (fun i : Fin S.zCount => eA (S.belowZ.vertex i.succ).val)
  let vEdges := List.ofFn (fun i : Fin S.vCount => eA (S.belowV.vertex i.succ).val)
  let lEdges := S.residual.map eA
  let bEdges := List.ofFn (fun i : Fin n => eB i.succ)
  let edges := [eA (O.branchRoot a), eB 0, eA D.u, eA D.z, eA D.v] ++
    (aEdges ++ (zEdges ++ (vEdges ++ (lEdges ++ bEdges))))
  have hEdges (e : G.edgeSet) : e ∈ edges := by
    obtain ⟨v, hv, _⟩ := O.edge_is_parent_edge hG e
    subst e
    rcases hBranches (O.branchOf v) with ha | hb
    · let va : O.BranchVertex a := ⟨v, ha⟩
      change eA va ∈ edges
      have h := List.mem_map_of_mem (f := eA) (S.branchVertices_mem va)
      simp only [DeepestForkChart.Schedules.branchVertices, ← S.retainedEntries_vertices,
        DeepestForkChart.Schedules.specialVertices, DeepestForkChart.Schedules.properZVertices,
        DeepestForkChart.Schedules.properVVertices, ParentRegion.Indexed.properVertices,
        List.map_append, List.map_cons, List.map_nil, List.map_map, List.map_ofFn, Function.comp_def,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      change (eA va = eA (O.branchRoot a) ∨ eA va ∈ aEdges) ∨
        (eA va = eA D.u ∨ eA va = eA D.z ∨ eA va = eA D.v) ∨
        eA va ∈ zEdges ∨ eA va ∈ vEdges ∨ eA va ∈ lEdges at h
      simp only [edges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      tauto
    · obtain ⟨i, hi⟩ := C.vertex.surjective ⟨v, hb⟩
      have he : eB i = O.edgeFromChild v :=
        congrArg (fun q : O.BranchVertex b => O.edgeFromChild q.val) hi
      rw [← he]
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [edges]
      · have h : eB j.succ ∈ bEdges := List.mem_ofFn.mpr ⟨j, rfl⟩
        exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_right _ h))))
  have hu : label (pa D.u) = mid forkU := hLabelSp (by simp [sp])
  have hz : label (pa D.z) = mid forkZ := hLabelSp (by simp [sp])
  have hv : label (pa D.v) = mid forkV := hLabelSp (by simp [sp])
  have hp : label (pa D.p) = old p := hLabelA S.retainedEntries_p
  have hRootA : edgeSum label (eA (O.branchRoot a)).val = old RootedChains.root := by
    change label (pa (O.branchRoot a)) + label (O.parent (O.branchRoot a).val) = _
    rw [show O.parent (O.branchRoot a).val = g from a.property, hg, add_zero]
    exact hLabelA S.retainedEntries_root
  have hRootB : edgeSum label (eB 0).val = final RootedChains.root := by
    change label (pb 0) + label (O.parent (C.vertex 0).val) = _
    rw [hLabelB, C.coeffAt_root, C.first, show O.parent (O.branchRoot b).val = g from b.property, hg, add_zero]
  have hSpecialU : edgeSum label (eA D.u).val = old p + mid forkU := by
    change label (pa D.u) + label (O.parent D.u.val) = _
    rw [show O.parent D.u.val = pa D.p from D.uChild, hu, hp, add_comm]
  have hSpecialZ : edgeSum label (eA D.z).val = mid forkU + mid forkZ := by
    change label (pa D.z) + label (O.parent D.z.val) = _
    rw [show O.parent D.z.val = pa D.u from D.zChild, hz, hu, add_comm]
  have hSpecialV : edgeSum label (eA D.v).val = old p + mid forkV := by
    change label (pa D.v) + label (O.parent D.v.val) = _
    rw [show O.parent D.v.val = pa D.p from D.vChild, hv, hp, add_comm]
  have hOldAdd (q r : Coeff) : old (plus q r) = old q + old r := by
    simp only [old, fork_old_add, fork_scale_add, evaluate_fork_add]
  have hMidAdd (q r : ForkForm) : mid (forkAdd q r) = mid q + mid r := by
    simp only [mid, fork_scale_add, fork_in_old_add, evaluate_fork_add]
  have hZAdd (q r : Coeff) : fromZ (plus q r) = fromZ q + fromZ r := by
    simp only [fromZ, fork_first_add, hMidAdd]
  have hVAdd (q r : Coeff) : fromV (plus q r) = fromV q + fromV r := by
    simp only [fromV, fork_second_add, hMidAdd]
  have hFinalAdd (q r : Coeff) : final (plus q r) = final q + final r := by
    simp only [final, fork_final_add, fork_in_old_add, evaluate_fork_add]
  have hAColours : aEdges.map (fun e => edgeSum label e.val) = (colours plus start as).map old := by
    change _ = (colours plus start S.retainedShifts).map old
    rw [← S.retainedRows_colours]
    unfold aEdges
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro row hRow
    obtain ⟨hEdge, hParent, hChild⟩ := S.retainedRows_actual hRow
    change label (pa row.child) + label (O.parent row.child.val) = old (plus row.label row.shift)
    rw [show O.parent row.child.val = pa row.parent from hEdge, hLabelA hChild, hLabelA hParent, hOldAdd]
  have hZColours : zEdges.map (fun e => edgeSum label e.val) = (colours plus start zs).map fromZ := by
    change _ = (colours plus start S.belowZ.shifts).map fromZ
    unfold zEdges
    rw [S.belowZ.properColours_in_order, List.map_ofFn, List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    change label (pa (S.belowZ.vertex i.succ).val) + label (O.parent (S.belowZ.vertex i.succ).val.val) =
      fromZ (plus (S.belowZ.coeffAt i.succ) (S.belowZ.coeffAt (S.belowZ.parentIndex i)))
    have h := S.belowZ.parentActual i
    change O.parent (S.belowZ.vertex i.succ).val.val = pa (S.belowZ.vertex (S.belowZ.parentIndex i)).val at h
    rw [h, hLabelZ, hLabelZ, hZAdd]
  have hVColours : vEdges.map (fun e => edgeSum label e.val) = (colours plus start vs).map fromV := by
    change _ = (colours plus start S.belowV.shifts).map fromV
    unfold vEdges
    rw [S.belowV.properColours_in_order, List.map_ofFn, List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    change label (pa (S.belowV.vertex i.succ).val) + label (O.parent (S.belowV.vertex i.succ).val.val) =
      fromV (plus (S.belowV.coeffAt i.succ) (S.belowV.coeffAt (S.belowV.parentIndex i)))
    have h := S.belowV.parentActual i
    change O.parent (S.belowV.vertex i.succ).val.val = pa (S.belowV.vertex (S.belowV.parentIndex i)).val at h
    rw [h, hLabelV, hLabelV, hVAdd]
  have hBColours : bEdges.map (fun e => edgeSum label e.val) = (colours plus start cs).map final := by
    change _ = (colours plus start C.shifts).map final
    unfold bEdges
    rw [C.properColours_in_order, List.map_ofFn, List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    change label (pb i.succ) + label (O.parent (C.vertex i.succ).val) =
      final (plus (C.coeffAt i.succ) (C.coeffAt (C.parentIndex i)))
    rw [← C.parentVertex, hLabelB, hLabelB, hFinalAdd]
  have hLColours : lEdges.map (fun e => edgeSum label e.val) =
      (List.range k).map (fun i => mid (forkLeaf x z i) + mid forkU) := by
    unfold lEdges
    rw [List.map_map, ← List.ofFn_getElem_eq_map, ← ofFn_val_eq_range, List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    change label (pa (S.residual.get i)) + label (O.parent (S.residual.get i).val) =
      mid (forkLeaf x z i.val) + mid forkU
    have hParent : O.parent (S.residual.get i).val = pa D.u :=
      ((S.residualMem _).mp (List.get_mem _ i)).1
    rw [hParent, hLabelL, hu]
  have hColours : edges.map (fun e => edgeSum label e.val) =
      deepestForkColours base as zs vs cs p k := by
    rw [deepestFork_colour_blocks]
    simp only [edges, List.map_append, List.map_cons, List.map_nil, hRootA, hRootB, hSpecialU,
      hSpecialZ, hSpecialV, hAColours, hZColours, hVColours, hLColours, hBColours]
    rfl
  have hArValues : ar.map Prod.snd = (RootedChains.root :: labels plus start as).map old := by
    simpa only [ar, List.map_map, Function.comp_def, as] using
      congrArg (List.map old) S.retainedEntries_coeffs
  have hZrValues : zr.map Prod.snd = (labels plus start zs).map fromZ := by
    simpa only [zr, List.map_ofFn, Function.comp_def, zs] using
      congrArg (List.map fromZ) S.belowZ.properCoefficients_in_order
  have hVrValues : vr.map Prod.snd = (labels plus start vs).map fromV := by
    simpa only [vr, List.map_ofFn, Function.comp_def, vs] using
      congrArg (List.map fromV) S.belowV.properCoefficients_in_order
  have hLrValues : lr.map Prod.snd = (List.range k).map (fun j => mid (forkLeaf x z j)) := by
    rw [← ofFn_val_eq_range, List.map_ofFn]
    simp only [List.map_ofFn, Function.comp_def]
  have hBrValues : br.map Prod.snd = (RootedChains.root :: labels plus start cs).map final := by
    simpa only [br, List.map_ofFn, Function.comp_def, IndexedBranch.coefficientRows, cs] using
      congrArg (List.map final) C.coefficients_in_order
  have hValues : (all.map Prod.fst).map label =
      0 :: (forkForms as zs vs cs p k).map (evaluateFork base) := by
    have hMap : (all.map Prod.fst).map label = all.map Prod.snd := by
      rw [List.map_map]
      exact List.map_congr_left (fun _ h => hLabel h)
    rw [hMap]
    simp only [all, List.map_cons, List.map_append, hArValues, hZrValues, hVrValues, hLrValues, hBrValues,
      sp, List.map_nil, forkForms, forkSpecials, forkMiddle, List.map_map, List.append_assoc, Function.comp_def,
      old, fromZ, fromV, mid, final, t, x, z, s, w]
  let missing := old start
  obtain ⟨hInj, hRooted, _, _⟩ := rootedInteger_of_colour_permutation g label hg
    (all.map Prod.fst) edges missing hCoverKeys hEdges
    (hValues.symm ▸ hNodup) (by rw [hValues, hColours]; exact hPerm)
  exact ⟨label, hInj, hRooted, hSpecialU.trans (deepestFork_special_zero base s.2 t p)⟩

end HarmoniousTrees
