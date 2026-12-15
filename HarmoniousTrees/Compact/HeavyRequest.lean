module

public import HarmoniousTrees.Compact.ArrowPatch
public import HarmoniousTrees.Compact.OrdinaryCycles

@[expose] public section

/-! The unmatched heavy leaves form one forward chain and therefore need
only one repair request. -/

namespace HarmoniousTrees.Compact

open RootedChains

theorem positive_trace_strict (w : ℤ) (shifts : List ℤ)
    (hPos : ∀ d ∈ shifts, 0 < d) :
    (labels Int.add w shifts ++ [output Int.add w shifts]).Pairwise (· < ·) := by
  have hBound (start : ℤ) (ds : List ℤ) (hd : ∀ d ∈ ds, 0 < d) :
      ∀ a ∈ labels Int.add start ds ++ [output Int.add start ds], start ≤ a := by
    induction ds generalizing start with
    | nil => simp [labels,output]
    | cons d tail ih =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact le_rfl
      · have hb := ih (start+d) (fun e he => hd _ (List.mem_cons_of_mem _ he)) a ha
        have hD := hd d List.mem_cons_self
        omega
  induction shifts generalizing w with
  | nil => simp [labels,output]
  | cons d tail ih =>
    change (w :: (labels Int.add (w+d) tail ++ [output Int.add (w+d) tail])).Pairwise (· < ·)
    rw [List.pairwise_cons]
    have ht : ∀ e ∈ tail, 0 < e := fun e he => hPos _ (List.mem_cons_of_mem _ he)
    refine ⟨fun a ha => ?_,ih (w+d) ht⟩
    have hb := hBound (w+d) tail ht a ha
    have hd := hPos d List.mem_cons_self
    omega

theorem positive_forward_rows (w : ℤ) {shifts : List ℤ} (hPos : ∀ d ∈ shifts, 0 < d) :
    (labels Int.add w shifts).Nodup ∧
    (∀ y ∈ labels Int.add w shifts, w ≤ y ∧ y < output Int.add w shifts) := by
  have h := positive_trace_strict w shifts hPos
  obtain ⟨hRows,_,hCross⟩ := List.pairwise_append.mp h
  refine ⟨hRows.imp (fun h => ne_of_lt h),?_⟩
  intro y hy
  refine ⟨?_,hCross y hy _ (by simp)⟩
  cases shifts with
  | nil => simp [labels] at hy
  | cons d tail =>
    rcases List.mem_cons.mp hy with rfl|hy
    · exact le_rfl
    · exact ((List.pairwise_cons.mp hRows).1 y hy).le

theorem integer_chain_output (w : ℤ) (steps : List ℤ) :
    output Int.add w steps = w+steps.sum := by
  induction steps generalizing w with
  | nil => simp [output]
  | cons d rest ih => simp [output,ih,add_assoc]

namespace PartialRows

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

theorem prepare_unmatched_heavy_chain (P : PartialRows parent root) (keys : List V)
    (hKeys : keys.Nodup) (hFresh : ∀ v ∈ keys, v ∉ P.used)
    (hParent : ∀ v ∈ keys, parent v ∈ P.used)
    (shifts : List ℤ) (hShifts : (keys.map (P.value ∘ parent)).Perm shifts)
    (hPos : ∀ d ∈ shifts, 0 < d) {upper missing : ℤ}
    (hUpper : ∀ y ∈ P.rows.map Prod.snd, y ≤ upper) (hP : P.Balanced missing) :
    let z := upper+1
    let Y := output Int.add z shifts
    ∃ Q : P.Patch, let R := Q.apply
      (Q.newRows.map Prod.fst).Perm keys ∧ Q.restore = ∅ ∧
      Q.newTemporary = keys.toFinset ∧ R.Balanced missing ∧
      (∀ v ∈ keys, parent v ∈ R.used) ∧
      (∀ a ∈ Q.newRows.map Prod.snd, z ≤ a ∧ a < Y) ∧
      let chain := R.children.filter (fun v => decide (v ∈ keys.toFinset))
      (z :: chain.map (fun v => R.value v+R.value (parent v))).Perm
        (Y :: chain.map R.colour) := by
  classical
  let z := upper+1
  let edges := shiftEdges z shifts
  have hEdgeShift : stepShifts edges = shifts := stepShifts_shiftEdges z shifts
  have hN := positive_forward_rows z hPos
  obtain ⟨Q,hOrder,hRows,hRestore,hTemp,hCols⟩ :=
    exists_arrow_patch P keys hKeys hFresh hParent edges
      (by change (keys.map (P.value ∘ parent)).Perm (stepShifts edges); rwa [hEdgeShift])
      ((shiftEdges_sources z shifts).symm ▸ hN.1)
      (fun a ha hOld => by
        have hh := (hN.2 a (shiftEdges_sources z shifts ▸ ha)).1
        have hh' := hUpper a hOld
        dsimp [z] at hh
        omega)
  have hKV : (Q.newRows.map Prod.fst).toFinset = keys.toFinset := by
    ext v
    simpa only [List.mem_toFinset] using hOrder.mem_iff (a := v)
  let QT : P.Patch := ⟨Q.newRows,∅,keys.toFinset,Q.new_keys_nodup,Q.new_values_nodup,
    Q.fresh_keys,Q.fresh_values,Finset.empty_subset _,
    fun _ h => (Finset.notMem_empty _ h).elim,
    fun v hv => List.mem_toFinset.mp (hKV.symm ▸ hv),
    fun v hv hn => (hn (hKV ▸ List.mem_toFinset.mpr hv)).elim⟩
  have hValues : QT.apply.rows = Q.apply.rows := rfl
  have hChild : (QT.apply.children.filter (fun v => decide (v ∈ keys.toFinset))).Perm
      (Q.newRows.map Prod.fst) := by
    apply (List.perm_ext_iff_of_nodup ((QT.apply.keys_nodup.filter _).filter _) Q.new_keys_nodup).mpr
    intro v
    constructor
    · intro h
      exact hOrder.mem_iff.mpr (List.mem_toFinset.mp (of_decide_eq_true (List.mem_filter.mp h).2))
    · intro h
      apply List.mem_filter.mpr
      refine ⟨List.mem_filter.mpr ⟨?_,decide_eq_true (fun e => Q.root_not_new (e ▸ h))⟩,?_⟩
      · change v ∈ QT.apply.used
        rw [QT.used_append]
        exact List.mem_append_right _ h
      · exact decide_eq_true (List.mem_toFinset.mpr (hOrder.mem_iff.mp h))
  have hVirtual (v : V) (hv : v ∈ Q.newRows.map Prod.fst) :
      QT.apply.colour v = QT.apply.value v := by
    apply QT.new_temporary_colour
    change v ∈ keys.toFinset
    rw [← hKV]
    exact List.mem_toFinset.mpr hv
  have hP₀ : QT.apply.Balanced missing := by
    apply QT.balance hP
    have hEmpty : QT.restoredChildren = [] := by simp [Patch.restoredChildren,QT]
    change (missing :: (QT.restoredChildren ++ Q.newRows.map Prod.fst).map QT.apply.colour).Perm
      (missing :: QT.restoredChildren.map P.colour ++ Q.newRows.map Prod.snd)
    simp only [hEmpty,List.nil_append,List.map_nil,List.cons_append]
    apply List.Perm.cons
    have h := List.map_congr_left hVirtual
    rw [h]
    exact List.Perm.of_eq (by
      rw [List.map_map]
      apply List.map_congr_left
      rintro ⟨v,y⟩ hv
      exact QT.value_added v y hv)
  refine ⟨QT,hOrder,rfl,rfl,hP₀,?_,?_,?_⟩
  · intro v hv
    rw [QT.used_append]
    exact List.mem_append_left _ (hParent v hv)
  · intro a ha
    exact hN.2 a ((hRows.trans (shiftEdges_sources z shifts)) ▸ ha)
  · have hActual :
      (Q.newRows.map Prod.fst).map (fun v => QT.apply.value v+QT.apply.value (parent v)) =
        edges.map Prod.snd := by
      rw [← hCols]
      apply List.map_congr_left
      intro v hv
      change Q.apply.value v+Q.apply.value (parent v) = Q.apply.colour v
      exact (Q.new_actual_colour hv (by rw [hTemp]; exact Finset.notMem_empty _)).symm
    have hTempCols : (Q.newRows.map Prod.fst).map QT.apply.colour = edges.map Prod.fst := by
      rw [← hRows,List.map_map]
      apply List.map_congr_left
      rintro ⟨v,y⟩ hv
      change QT.apply.colour v = y
      rw [hVirtual v (List.mem_map.mpr ⟨(v,y),hv,rfl⟩)]
      exact QT.value_added v y hv
    have hEqu := (chain_balance Int.add z shifts)
    have hPerm : (z :: edges.map Prod.snd).Perm
        (output Int.add z shifts :: edges.map Prod.fst) := by
      rw [shiftEdges_targets,shiftEdges_sources]
      exact (List.Perm.of_eq hEqu).trans (List.perm_append_singleton _ _)
    have hFirst := (hChild.map (fun v => QT.apply.value v+QT.apply.value (parent v))).cons z
    have hLast := (hChild.map QT.apply.colour).cons (output Int.add z shifts)
    rw [hActual] at hFirst
    rw [hTempCols] at hLast
    exact hFirst.trans (hPerm.trans hLast.symm)

end PartialRows

end HarmoniousTrees.Compact
