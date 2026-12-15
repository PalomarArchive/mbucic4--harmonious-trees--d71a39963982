module

public import HarmoniousTrees.Compact.FreePacket
public import HarmoniousTrees.Compact.GraphClosingRound

@[expose] public section

/-! A real or simulated zero child and its attached forest realize one
graph closing group. -/

namespace HarmoniousTrees.Compact.FreePacket

open RootedChains TwoRootedChains

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {P : PartialRows parent root} (F : FreePacket P)

def seedRows : List RawRow := (F.rows.map Prod.snd).map (fun o => ⟨(0,1),o⟩)

theorem seedRows_length : F.seedRows.length = (F.rows.map Prod.fst).length := by
  simp [seedRows]

theorem seedRows_nodup : F.seedRows.Nodup := by
  apply F.offsets_nodup.map
  intro _ _ he
  exact congrArg RawRow.offset he

theorem seedRows_positive (r : RawRow) (h : r ∈ F.seedRows) :
    r.coeff.1 = 0 ∧ 0 < r.coeff.2 := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  exact ⟨rfl,Nat.zero_lt_one⟩

variable {T : SimpleGraph V} {O : RootedOrientation T root}
  {order : List {v : V // v ≠ root}}

def closingGroup (schedule : O.BoundaryOrderedForest (F.rows.map Prod.fst) order)
    (hOrder : order ≠ []) : ClosingGroup :=
  ClosingForest.group schedule F.seedRows F.seedRows_length F.seedRows_nodup
    F.seedRows_positive hOrder

theorem install_closing_group
    (hActual : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v)
    (schedule : O.BoundaryOrderedForest (F.rows.map Prod.fst) order) (hOrder : order ≠ [])
    (w x : ℤ)
    (hOld : ∀ y ∈ (F.translated x).map Prod.snd, y ∉ P.rows.map Prod.snd)
    (hDistinct : (order.map Subtype.val).Nodup)
    (hNewKeys : ∀ v ∈ order.map Subtype.val, v ∉ P.used ∧ v ∉ F.rows.map Prod.fst)
    (hValN : ((F.closingGroup schedule hOrder).chainLabels.map (evalRaw w x)).Nodup)
    (hNewValues : ∀ y ∈ (F.closingGroup schedule hOrder).chainLabels.map (evalRaw w x),
      y ∉ P.rows.map Prod.snd ∧ y ∉ (F.translated x).map Prod.snd) :
    ∃ Q : P.Patch, Q.newRows.map Prod.fst = F.rows.map Prod.fst ++ order.map Subtype.val ∧
      Q.newRows.map Prod.snd = (F.translated x).map Prod.snd ++
        (F.closingGroup schedule hOrder).chainLabels.map (evalRaw w x) ∧
      Q.restore = ∅ ∧ Q.newTemporary = F.temporary ∧
      Q.Transfer [w] [evalRaw w x (F.closingGroup schedule hOrder).terminal] := by
  obtain ⟨Q,hPreRows,hPreRestore,hPreTemp,hPre,hPreLabels⟩ := F.install x hOld
  let g := F.closingGroup schedule hOrder
  have hSeedLabels : (F.rows.map Prod.fst).map Q.apply.value = F.seedRows.map (evalRaw w x) := by
    simp only [seedRows,List.map_map,Function.comp_def]
    apply List.map_congr_left
    rintro ⟨v,o⟩ hv
    rw [hPreLabels v o hv]
    simp [evalRaw]
  have hSeedsReady (v : V) (hv : v ∈ F.rows.map Prod.fst) : v ∈ Q.apply.used := by
    rw [Q.used_append,hPreRows,F.translated_keys]
    exact List.mem_append_right _ hv
  have hOrderReady (v : V) (hv : v ∈ order.map Subtype.val) : v ∉ Q.apply.used := by
    rw [Q.used_append,hPreRows,F.translated_keys,List.mem_append]
    exact not_or_intro (hNewKeys v hv).1 (hNewKeys v hv).2
  have hValReady (y : ℤ) (hy : y ∈ g.chainLabels.map (evalRaw w x)) :
      y ∉ Q.apply.rows.map Prod.snd := by
    rw [Q.values_append,hPreRows,List.mem_append]
    exact not_or_intro (hNewValues y hy).1 (hNewValues y hy).2
  obtain ⟨R,hForestKeys,hForestVals,hRestore,hTemp,hCols⟩ :=
    ClosingForest.exists_forest_patch Q.apply hActual schedule F.seedRows w x hSeedLabels hSeedsReady
      hDistinct hOrderReady hValN hValReady
  have hTransfer : R.Transfer [w] [evalRaw w x g.terminal] :=
    PartialRows.Patch.forest_transfer R _ w x hRestore hForestVals hCols
  refine ⟨Q.compose R,?_,?_,?_,?_,?_⟩
  · change (Q.newRows ++ R.newRows).map Prod.fst = _
    rw [List.map_append,hForestKeys,hPreRows,F.translated_keys]
  · change (Q.newRows ++ R.newRows).map Prod.snd = _
    rw [List.map_append,hForestVals,hPreRows]
    rfl
  · change Q.restore ∪ (R.restore ∩ P.temporary) = ∅
    rw [hPreRestore,hRestore,Finset.empty_inter,Finset.empty_union]
  · change (Q.newTemporary \ R.restore) ∪ R.newTemporary = _
    rw [hPreTemp,hRestore,hTemp,Finset.sdiff_empty,Finset.union_empty]
  · simpa only [List.nil_append] using PartialRows.Patch.transfer_compose hPre hTransfer

end HarmoniousTrees.Compact.FreePacket
