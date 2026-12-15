module

public import HarmoniousTrees.RootedRowAssignment
public import HarmoniousTrees.Compact.LongGap

@[expose] public section

/-! Place the rows of an integer neutral path in an actual vertex table. -/

namespace HarmoniousTrees.Compact

variable {V : Type*} [DecidableEq V]

private theorem nodup_append_zip_fst (old : List (V × ℤ)) (middle : List V) (xs : List ℤ)
    (hOld : (old.map Prod.fst).Nodup) (hMiddle : middle.Nodup) (hLen : xs.length = middle.length)
    (hDisjoint : ∀ v ∈ middle, v ∉ old.map Prod.fst) :
    ((old ++ middle.zip xs).map Prod.fst).Nodup := by
  rw [List.map_append,List.map_fst_zip hLen.ge]
  exact List.nodup_append.mpr ⟨hOld,hMiddle,fun u hu v hv he => hDisjoint v hv (he ▸ hu)⟩

theorem append_path_rows (old : List (V × ℤ)) (p q : V) (middle : List V) (xs : List ℤ)
    (hOld : (old.map Prod.fst).Nodup) (hMiddle : middle.Nodup) (hLen : xs.length = middle.length)
    (hDisjoint : ∀ v ∈ middle, v ∉ old.map Prod.fst)
    (hP : p ∈ old.map Prod.fst) (hQ : q ∈ old.map Prod.fst)
    (hGap : NeutralGap (rowLabel old p) (rowLabel old q) xs) :
    let rows := old ++ middle.zip xs
    ((rows.map Prod.fst).Nodup) ∧
      (∀ v ∈ old.map Prod.fst, rowLabel rows v = rowLabel old v) ∧
      (middle.map (rowLabel rows) = xs) ∧
      (pathSums ((p :: middle ++ [q]).map (rowLabel rows))).Perm
        (rowLabel old q :: xs) := by
  let rows := old ++ middle.zip xs
  have hRows : (rows.map Prod.fst).Nodup := nodup_append_zip_fst old middle xs hOld hMiddle hLen hDisjoint
  have hKeep (v : V) (hv : v ∈ old.map Prod.fst) : rowLabel rows v = rowLabel old v := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    rw [rowLabel_of_mem hRows (List.mem_append_left _ ht),rowLabel_of_mem hOld ht]
  have hMiddleRows : (middle.zip xs).map Prod.fst = middle := List.map_fst_zip hLen.ge
  have hMiddleVals : (middle.zip xs).map Prod.snd = xs := List.map_snd_zip hLen.le
  have hNew : middle.map (rowLabel rows) = xs := by
    calc
      _ = ((middle.zip xs).map Prod.fst).map (rowLabel rows) :=
        congrArg (List.map (rowLabel rows)) hMiddleRows.symm
      _ = (middle.zip xs).map Prod.snd := by
        rw [List.map_map]
        apply List.map_congr_left
        intro r hr
        exact rowLabel_of_mem hRows (List.mem_append_right _ hr)
      _ = xs := hMiddleVals
  refine ⟨hRows,hKeep,hNew,?_⟩
  change (pathSums ((p :: middle ++ [q]).map (rowLabel rows))).Perm (rowLabel old q :: xs)
  simpa only [List.map_cons,List.map_append,List.map_nil,hKeep p hP,hKeep q hQ,hNew]
    using (show (pathSums (rowLabel old p :: xs ++ [rowLabel old q])).Perm
      (rowLabel old q :: xs) from hGap)

theorem pathSums_actual_parents (parent : V → V) (label : V → ℤ) (path : List V)
    (hPath : path.IsChain (fun u v => parent v = u)) :
    pathSums (path.map label) = path.tail.map (fun v => label (parent v)+label v) := by
  induction path with
  | nil => rfl
  | cons u tail ih =>
    cases tail with
    | nil => rfl
    | cons v tail =>
      have h := List.isChain_cons_cons.mp hPath
      simp only [List.map_cons,List.tail_cons,pathSums,h.1]
      exact congrArg (List.cons (label u+label v)) (ih h.2)

end HarmoniousTrees.Compact
