module

public import HarmoniousTrees.Compact.ClosingForest
public import HarmoniousTrees.Compact.PartialRows

@[expose] public section

/-! Install a parent-ordered forest with the chosen affine closing
parameter and compute its actual incoming colours. -/

namespace HarmoniousTrees.Compact.ClosingForest

open RootedChains TwoRootedChains

variable {V : Type*} [DecidableEq V] {T : SimpleGraph V} {root : V}
  {parent : V → V} {O : RootedOrientation T root}
  {seeds : List V} {order : List {v : V // v ≠ root}}

theorem exists_forest_patch (P : PartialRows parent root)
    (hActual : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v)
    (F : O.BoundaryOrderedForest seeds order) (seedRows : List RawRow)
    (w x : ℤ) (hSeedLabels : seeds.map P.value = seedRows.map (evalRaw w x))
    (hSeedsReady : ∀ v ∈ seeds, v ∈ P.used) (hOrder : (order.map Subtype.val).Nodup)
    (hFresh : ∀ v ∈ order.map Subtype.val, v ∉ P.used)
    (hValN : ((labels rawAdd rawStart (rawShifts seedRows rawStart F.parents)).map
      (evalRaw w x)).Nodup)
    (hValFresh : ∀ y ∈ (labels rawAdd rawStart (rawShifts seedRows rawStart F.parents)).map
      (evalRaw w x), y ∉ P.rows.map Prod.snd) :
    ∃ Q : P.Patch, Q.newRows.map Prod.fst = order.map Subtype.val ∧
      Q.newRows.map Prod.snd =
        (labels rawAdd rawStart (rawShifts seedRows rawStart F.parents)).map (evalRaw w x) ∧
      Q.restore = ∅ ∧ Q.newTemporary = ∅ ∧
      (Q.newRows.map Prod.fst).map Q.apply.colour =
        (colours rawAdd rawStart (rawShifts seedRows rawStart F.parents)).map (evalRaw w x) := by
  let shifts := rawShifts seedRows rawStart F.parents
  let values := (labels rawAdd rawStart shifts).map (evalRaw w x)
  let L := (order.map Subtype.val).zip values
  have hLen : values.length = order.length := by
    simp [values,shifts,RootedOrientation.BoundaryOrderedForest.parents]
  have hKey : L.map Prod.fst = order.map Subtype.val :=
    List.map_fst_zip (by simpa only [List.length_map] using hLen.ge)
  have hValues : L.map Prod.snd = values :=
    List.map_snd_zip (by simpa only [List.length_map] using hLen.le)
  let Q : P.Patch := ⟨L,∅,∅,hKey.symm ▸ hOrder,hValues.symm ▸ hValN,
    fun v hv => hFresh v (hKey ▸ hv), (fun y hy => by
      apply hValFresh y
      change y ∈ values
      rwa [← hValues]),
    Finset.empty_subset _,
    fun v hv => (Finset.notMem_empty v hv).elim,
    fun v hv => (Finset.notMem_empty v hv).elim,
    fun v hv _ => by
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (hKey ▸ hv)
      obtain ⟨i,hi,hei⟩ := List.getElem_of_mem hu
      let j : Fin order.length := ⟨i,hi⟩
      have hOld : O.parent u ∈ seeds ++ order.map Subtype.val := by
        have hh := F.parentActual j
        change (seeds ++ order.map Subtype.val)[F.parentIndex j]? = some (O.parent order[i]) at hh
        rw [hei] at hh
        exact List.mem_of_getElem? hh
      rw [hActual u,hKey]
      rcases List.mem_append.mp hOld with ho|hn
      · exact List.mem_append_left _ (hSeedsReady _ ho)
      · exact List.mem_append_right _ hn⟩
  have hRows : (order.map Subtype.val).map Q.apply.value = values := by
    calc
      _ = (L.map Prod.fst).map Q.apply.value := congrArg (List.map Q.apply.value) hKey.symm
      _ = L.map Prod.snd := by
        rw [List.map_map]
        apply List.map_congr_left
        rintro ⟨v,y⟩ h
        exact Q.value_added v y h
      _ = values := hValues
  have hOld : seeds.map Q.apply.value = seedRows.map (evalRaw w x) := by
    rw [← hSeedLabels]
    exact List.map_congr_left (fun v hv => Q.value_kept v (hSeedsReady v hv))
  have hC := colour_values F Q.apply.value Int.add (evalRaw w x) (evalRaw_add _ _)
    seedRows rawStart hOld (by simpa only [List.map_map] using hRows)
  refine ⟨Q,hKey,hValues,rfl,rfl,?_⟩
  change (L.map Prod.fst).map Q.apply.colour = _
  rw [hKey,List.map_map,← hC]
  apply List.map_congr_left
  intro v hv
  have hvQ : v.val ∈ Q.newRows.map Prod.fst := hKey.symm ▸ List.mem_map_of_mem hv
  rw [Function.comp_apply,Q.new_actual_colour hvQ (Finset.notMem_empty _),hActual v]
  rfl

end HarmoniousTrees.Compact.ClosingForest
