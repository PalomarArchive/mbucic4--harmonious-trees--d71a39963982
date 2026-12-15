module

public import HarmoniousTrees.BranchSchedule
public import HarmoniousTrees.TwoRootedChains

@[expose] public section

/-! Parent-before-child indexing for forests whose starting parents have fixed labels. -/

namespace HarmoniousTrees.RootedOrientation

open RootedChains TwoRootedChains

variable {W : Type*} {H : SimpleGraph W} {p : W}

structure IndexedForest (O : RootedOrientation H p) (boundary : List W)
    (region : Set {x : W // x ≠ p}) (n : ℕ) where
  vertex : Fin n ≃ region
  parentIndex : Fin n → ℕ
  parentEarlier : ∀ i, parentIndex i < boundary.length + i.val
  parentActual : ∀ i,
    (boundary ++ List.ofFn (fun j => (vertex j).val.val))[parentIndex i]? =
      some (O.parent (vertex i).val)

/-- Sort the new vertices by distance, with a prefix of already assigned boundary parents. -/
noncomputable def indexedForest (O : RootedOrientation H p) (boundary : List W)
    (region : Set {x : W // x ≠ p}) [Fintype region]
    (hClosed : ∀ v : region, O.parent v.val ∈ boundary ∨ ∃ w : region, w.val.val = O.parent v.val) :
    O.IndexedForest boundary region (Fintype.card region) := by
  classical
  let rank (v : region) := H.dist v.val.val p
  let vertex := increasingEnumeration rank
  let index (i : Fin (Fintype.card region)) : ℕ :=
    if h : O.parent (vertex i).val ∈ boundary then boundary.idxOf (O.parent (vertex i).val) else
      boundary.length + (vertex.symm ((hClosed (vertex i)).resolve_left h).choose).val
  refine ⟨vertex, index, ?_, ?_⟩
  · intro i
    unfold index
    split
    · rename_i h
      exact (List.idxOf_lt_length_of_mem h).trans_le (Nat.le_add_right _ _)
    · rename_i h
      let q := ((hClosed (vertex i)).resolve_left h).choose
      have hq : q.val.val = O.parent (vertex i).val := ((hClosed (vertex i)).resolve_left h).choose_spec
      have hRank : rank q < rank (vertex i) := by
        unfold rank
        rw [hq]
        have hd := O.parentDistance (vertex i).val
        omega
      have hEarlier := increasingEnumeration_earlier (rank := rank) hRank
      have hi : (vertex.symm (vertex i)).val = i.val := by simp
      change boundary.length + (vertex.symm q).val < boundary.length + i.val
      exact Nat.add_lt_add_left (hi ▸ hEarlier) _
  · intro i
    unfold index
    split
    · rename_i h
      have hBound := List.idxOf_lt_length_of_mem h
      rw [List.getElem?_append_left hBound, List.getElem?_eq_getElem hBound, List.getElem_idxOf]
    · rename_i h
      let q := ((hClosed (vertex i)).resolve_left h).choose
      have hq : q.val.val = O.parent (vertex i).val := ((hClosed (vertex i)).resolve_left h).choose_spec
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      change (List.ofFn (fun j => (vertex j).val.val))[(vertex.symm q).val]? = _
      have hBound : (vertex.symm q).val < (List.ofFn (fun j => (vertex j).val.val)).length := by
        simpa only [List.length_ofFn] using (vertex.symm q).isLt
      rw [List.getElem?_eq_getElem hBound, List.getElem_ofFn]
      change some (vertex (vertex.symm q)).val.val = _
      rw [Equiv.apply_symm_apply, hq]

namespace IndexedForest

variable {O : RootedOrientation H p} {boundary : List W} {region : Set {x : W // x ≠ p}} {n : ℕ}

def indices (C : O.IndexedForest boundary region n) : List ℕ := List.ofFn C.parentIndex

theorem indices_valid (C : O.IndexedForest boundary region n) : ValidParents boundary.length C.indices :=
  validParents_ofFn _ _ C.parentEarlier

def plan (C : O.IndexedForest boundary region n) (multiples : List ℕ)
    (hLength : multiples.length = boundary.length) (hPositive : ∀ m ∈ multiples, 0 < m) : ForestPlan where
  multiples := multiples
  shifts := scheduleShifts (forestParents multiples) start C.indices
  positive := hPositive
  valid := scheduleShifts_earlier (by simpa [forestParents, hLength] using C.indices_valid) (fun _ h => h)

theorem plan_shifts_length (C : O.IndexedForest boundary region n) (multiples : List ℕ)
    (hLength : multiples.length = boundary.length) (hPositive : ∀ m ∈ multiples, 0 < m) :
    (C.plan multiples hLength hPositive).shifts.length = n := by
  simp [plan, scheduleShifts_length, indices]

theorem plan_shifts_parent_lookup (C : O.IndexedForest boundary region n) (multiples : List ℕ)
    (hLength : multiples.length = boundary.length) (hPositive : ∀ m ∈ multiples, 0 < m) :
    let F := C.plan multiples hLength hPositive
    F.shifts = List.ofFn (fun i => (forestParents multiples ++ F.rows)[C.parentIndex i]?.getD root) := by
  have h := scheduleShifts_eq_final_lookup (prior := forestParents multiples) (input := start)
    (by simpa [forestParents, hLength] using C.indices_valid)
  simpa [plan, ForestPlan.rows, indices, List.map_ofFn, Function.comp_def] using h

end IndexedForest

end HarmoniousTrees.RootedOrientation
