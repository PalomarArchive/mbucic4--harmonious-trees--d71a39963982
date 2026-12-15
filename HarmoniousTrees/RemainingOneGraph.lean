module

public import HarmoniousTrees.RemainingGraphCertificates
public import HarmoniousTrees.RemainingRooted
public import HarmoniousTrees.RemainingPartition

@[expose] public section

/-!
Apply the exceptional one-child construction to actual edges, once its
ordered descendant forest and the two lists of remaining leaf children are
given.
-/

namespace HarmoniousTrees

open RootedOrientation RootedChains ShallowBranches RemainingRooted

theorem rootedInteger_of_remaining_one_chart {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (u v a b c d : {w : {x : V // x ≠ g} // w ≠ belowLeafRoot hLeaf})
    (older aLeaves bLeaves : List {w : {x : V // x ≠ g} // w ≠ belowLeafRoot hLeaf})
    (F : O.OrderedForest [v, d, c] older)
    (hu : O.parent u = belowLeafRoot hLeaf) (hv : O.parent v = belowLeafRoot hLeaf)
    (ha : O.parent a = u.val) (hb : O.parent b = v.val)
    (hc : O.parent c = a.val) (hd : O.parent d = b.val)
    (hA : ∀ w ∈ aLeaves, O.parent w = a.val) (hB : ∀ w ∈ bLeaves, O.parent w = b.val)
    (hKeys : ([u, a, b, v, c, d] ++ (older ++ (aLeaves ++ bLeaves))).Nodup)
    (hCover : ∀ w, w ∈ [u, a, b, v, c, d] ++ (older ++ (aLeaves ++ bLeaves))) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label ∧ label p = 0 := by
  classical
  let pOld := belowLeafRoot hLeaf
  let r := aLeaves.length
  let t := bLeaves.length
  let run := extremeRun 2 2 [2, -2, 1] F.slots
  let B := run.depth + 1
  let aValue := -B - 2
  let bValue := -B
  let uValue := run.high + (r + 1 : ℕ) * (B + 2) + (t : ℤ) * B
  let before := uValue + aValue
  let shifts := List.replicate r aValue ++ List.replicate t bValue
  let leaves := aLeaves ++ bLeaves
  let olderRows := (older.map Subtype.val).zip run.rows
  let leafRows := (leaves.map Subtype.val).zip (labels Int.add before shifts)
  let rows := [(pOld, (0 : ℤ)), (u.val, uValue), (a.val, aValue), (b.val, bValue),
    (v.val, 1), (c.val, 2), (d.val, -2)] ++ (olderRows ++ leafRows)
  have hOLen : (older.map Subtype.val).length = run.rows.length := by simp [run]
  have hLLen : (leaves.map Subtype.val).length = (labels Int.add before shifts).length := by
    simp [leaves, shifts, r, t]
  have hOFst : olderRows.map Prod.fst = older.map Subtype.val := List.map_fst_zip hOLen.le
  have hLFst : leafRows.map Prod.fst = leaves.map Subtype.val := List.map_fst_zip hLLen.le
  have hOSnd : olderRows.map Prod.snd = run.rows := List.map_snd_zip hOLen.ge
  have hLSnd : leafRows.map Prod.snd = labels Int.add before shifts := List.map_snd_zip hLLen.ge
  have hRowsFst : rows.map Prod.fst = pOld ::
      ([u, a, b, v, c, d] ++ (older ++ (aLeaves ++ bLeaves))).map Subtype.val := by
    simp only [rows, List.map_append, List.map_cons, hOFst, hLFst, leaves,
      List.cons_append, List.nil_append]
  have hTableKeys : (rows.map Prod.fst).Nodup := by
    rw [hRowsFst]
    refine List.nodup_cons.mpr ⟨?_, hKeys.map Subtype.val_injective⟩
    intro h
    obtain ⟨w, _, hw⟩ := List.mem_map.mp h
    exact w.property hw
  let old := rowLabel rows
  let label (w : V) : ℤ := if hw : w ≠ g then old ⟨w, hw⟩ else 0
  have hLabel (w : {x : V // x ≠ g}) : label w.val = old w := by
    change (if hw : w.val ≠ g then old ⟨w.val, hw⟩ else 0) = old w
    rw [dite_eq_left w.property]
  have hVal {w : {x : V // x ≠ g}} {value : ℤ} (h : (w, value) ∈ rows) : label w.val = value :=
    (hLabel w).trans (rowLabel_of_mem hTableKeys h)
  have hp0 : label p = 0 := hVal (w := pOld) (by simp [rows])
  have hU : label u.val.val = uValue := hVal (w := u.val) (by simp [rows])
  have hV : label v.val.val = 1 := hVal (w := v.val) (by simp [rows])
  have hAValue : label a.val.val = aValue := hVal (w := a.val) (by simp [rows])
  have hBValue : label b.val.val = bValue := hVal (w := b.val) (by simp [rows])
  have hC : label c.val.val = 2 := hVal (w := c.val) (by simp [rows])
  have hD : label d.val.val = -2 := hVal (w := d.val) (by simp [rows])
  have hOMap : older.map (fun w => label w.val.val) = run.rows := by
    have h := rowLabel_map_of_rows hTableKeys (localRows := olderRows)
      (fun w hw => List.mem_append_right _ (List.mem_append_left _ hw))
    rw [hOFst, hOSnd] at h
    simpa only [List.map_map, Function.comp_def, hLabel] using h
  have hLMap : leaves.map (fun w => label w.val.val) = labels Int.add before shifts := by
    have h := rowLabel_map_of_rows hTableKeys (localRows := leafRows)
      (fun w hw => List.mem_append_right _ (List.mem_append_right _ hw))
    rw [hLFst, hLSnd] at h
    simpa only [List.map_map, Function.comp_def, hLabel] using h
  have hLParent : leaves.map (fun w => label (O.parent w).val) = shifts := by
    have ha' : aLeaves.map (fun w => label (O.parent w).val) = List.replicate r aValue := by
      rw [← List.map_const]
      apply List.map_congr_left
      intro w hw
      rw [hA w hw, hAValue]
      rfl
    have hb' : bLeaves.map (fun w => label (O.parent w).val) = List.replicate t bValue := by
      rw [← List.map_const]
      apply List.map_congr_left
      intro w hw
      rw [hB w hw, hBValue]
      rfl
    simp only [leaves, shifts, List.map_append, ha', hb']
  let colour (w : {w : {x : V // x ≠ g} // w ≠ pOld}) := label w.val.val + label (O.parent w).val
  have hLColours : leaves.map colour = colours Int.add before shifts := by
    change leaves.map (fun w => Int.add (label w.val.val) (label (O.parent w).val)) = _
    rw [map_endpoint_sums _ Int.add, hLMap, hLParent, colours_eq_zip_labels]
  have hOColours : older.map colour = run.colours := by
    apply F.edge_colours (fun w => label w.val) 2 2 [2, -2, 1]
    · simp only [List.map_cons, Function.comp_def, hV, hD, hC]
      rfl
    · exact hOMap
  have hCu : colour u = uValue := by
    change label u.val.val + label (O.parent u).val = uValue
    rw [hu, hU, show label (belowLeafRoot hLeaf).val = 0 from hp0, add_zero]
  have hCv : colour v = 1 := by
    change label v.val.val + label (O.parent v).val = 1
    rw [hv, hV, show label (belowLeafRoot hLeaf).val = 0 from hp0, add_zero]
  have hCa : colour a = before := by
    change label a.val.val + label (O.parent a).val = uValue + aValue
    rw [ha, hAValue, hU, add_comm]
  have hCb : colour b = 1 + bValue := by
    change label b.val.val + label (O.parent b).val = 1 + bValue
    rw [hb, hBValue, hV, add_comm]
  have hCc : colour c = aValue + 2 := by
    change label c.val.val + label (O.parent c).val = aValue + 2
    rw [hc, hC, hAValue, add_comm]
  have hCd : colour d = bValue - 2 := by
    change label d.val.val + label (O.parent d).val = bValue - 2
    rw [hd, hD, hBValue]
    omega
  let ordering := [u, d, c, v, a] ++ (leaves ++ ([b] ++ older))
  have hOrdering (w : {w : {x : V // x ≠ g} // w ≠ pOld}) : w ∈ ordering := by
    have h := hCover w
    simp only [ordering, leaves, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    tauto
  have hVertices (w : {x : V // x ≠ g}) : w ∈ rows.map Prod.fst := by
    rw [hRowsFst]
    by_cases he : w = pOld
    · exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := Subtype.val) (hCover ⟨w, he⟩))
  have hValues : (rows.map Prod.fst).map (fun w => label w.val) =
      [0, uValue, aValue, bValue, 1, 2, -2] ++ (run.rows ++ labels Int.add before shifts) := by
    have hEval : (rows.map Prod.fst).map (fun w => label w.val) = rows.map Prod.snd :=
      (List.map_congr_left (fun w _ => hLabel w)).trans (map_rowLabel hTableKeys)
    rw [hEval]
    simp only [rows, List.map_append, List.map_cons, List.map_nil, hOSnd, hLSnd]
  have hColours : 0 :: ordering.map colour = [0, uValue, bValue - 2, aValue + 2, 1] ++
      ((before :: colours Int.add before shifts) ++ ((1 + bValue) :: run.colours)) := by
    simp only [ordering, List.map_append, List.map_cons, hCu, hCd, hCc, hCv,
      hCa, hCb, hOColours, hLColours, List.cons_append, List.nil_append]
  have hSchedule : ValidSlots 3 F.slots := F.slots_valid
  have cert := remaining_one_child F.slots hSchedule r t
  change ([0, uValue, aValue, bValue, 1, 2, -2] ++ (run.rows ++ labels Int.add before shifts)).Nodup ∧
    ([0, uValue, bValue - 2, aValue + 2, 1] ++
      ((before :: colours Int.add before shifts) ++ ((1 + bValue) :: run.colours))).Perm
      ([0, uValue, aValue, bValue, 1, 2, -2] ++ (run.rows ++ labels Int.add before shifts)) at cert
  rw [← hValues, ← hColours] at cert
  exact ⟨label, rootedInteger_of_belowLeaf_double_zero hG hLeaf label (by simp [label]) hp0 O
    (rows.map Prod.fst) hVertices ordering hOrdering cert.1 cert.2, hp0⟩

theorem rootedInteger_of_remaining_one_child {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (Q : O.RemainingSix)
    (hOnly : ∀ w : {w : {x : V // x ≠ g} // w ≠ belowLeafRoot hLeaf},
      O.parent w = Q.u.val.val → w = Q.a.val) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label ∧ label p = 0 := by
  classical
  let index (i : Fin Q.older.length) := (Q.older_parent_index_one_child hOnly i).choose
  let F : O.OrderedForest Q.seeds Q.older :=
    ⟨fun i => (index i).val, fun i => (Q.older_parent_index_one_child hOnly i).choose_spec.1,
      fun i => (Q.older_parent_index_one_child hOnly i).choose_spec.2⟩
  exact rootedInteger_of_remaining_one_chart hG hLeaf O Q.u.val Q.v.val Q.a.val Q.b.val Q.c.val Q.d.val
    Q.older Q.aLeaves Q.bLeaves F Q.parent_u Q.parent_v Q.parent_a Q.parent_b Q.parent_c Q.parent_d
    (fun w hw => ((Q.aLeaves_mem w).mp hw).1) (fun w hw => ((Q.bLeaves_mem w).mp hw).1)
    Q.vertices_nodup Q.vertices_mem

end HarmoniousTrees
