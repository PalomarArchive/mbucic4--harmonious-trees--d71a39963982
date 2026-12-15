module

public import HarmoniousTrees.TwoChainForest

@[expose] public section

/-!
A parent-ordered forest may use the graph root itself as a fixed boundary
parent.
-/

namespace HarmoniousTrees.RootedOrientation

open RootedChains

variable {W : Type*} {H : SimpleGraph W} {p : W} {O : RootedOrientation H p}

structure BoundaryOrderedForest (O : RootedOrientation H p)
    (seeds : List W) (order : List {w : W // w ≠ p}) where
  parentIndex : Fin order.length → ℕ
  earlier : ∀ i, parentIndex i < seeds.length + i.val
  parentActual : ∀ i,
    (seeds ++ order.map Subtype.val)[parentIndex i]? = some (O.parent order[i.val])

def IndexedForest.boundaryOrdered {seeds : List W} {region : Set {w : W // w ≠ p}} {n : ℕ}
    (C : O.IndexedForest seeds region n) :
    O.BoundaryOrderedForest seeds (List.ofFn fun i => (C.vertex i).val) where
  parentIndex i := C.parentIndex ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩
  earlier i := C.parentEarlier ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩
  parentActual i := by
    simp only [List.map_ofFn, List.getElem_ofFn]
    exact C.parentActual ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩

def OrderedForest.asBoundary {seeds order : List {w : W // w ≠ p}} (F : O.OrderedForest seeds order) :
    O.BoundaryOrderedForest (seeds.map Subtype.val) order where
  parentIndex := F.parentIndex
  earlier i := by simpa only [List.length_map] using F.earlier i
  parentActual i := by
    have hLen : F.parentIndex i < (seeds ++ order).length := by
      rw [List.length_append]
      exact (F.earlier i).trans_le (Nat.add_le_add_left i.isLt.le _)
    rw [← List.map_append, List.getElem?_map, List.getElem?_eq_getElem hLen, Option.map_some]
    exact congrArg some (F.parentActual i).symm

namespace BoundaryOrderedForest

variable {seeds : List W} {order : List {w : W // w ≠ p}}

def parents (F : O.BoundaryOrderedForest seeds order) : List ℕ :=
  List.ofFn F.parentIndex

theorem parents_valid (F : O.BoundaryOrderedForest seeds order) : ValidParents seeds.length F.parents :=
  validParents_ofFn _ _ F.earlier

theorem parent_values {A : Type*} (F : O.BoundaryOrderedForest seeds order) (value : W → A) (fallback : A) :
    order.map (value ∘ O.parent) =
      F.parents.map (fun i => ((seeds ++ order.map Subtype.val).map value)[i]?.getD fallback) := by
  apply List.ext_getElem
  · simp [parents]
  · intro i hLeft hRight
    have hi : i < order.length := by simpa using hLeft
    let j : Fin order.length := ⟨i, hi⟩
    rw [← Option.some_inj, ← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, parents,
      List.getElem?_ofFn, hi, dite_eq_left, Option.some.injEq, Function.comp_def]
    rw [show (seeds ++ order.map Subtype.val)[F.parentIndex ⟨i, hi⟩]? =
      some (O.parent order[i]) from F.parentActual j]
    rfl

theorem mapped_chain_colours {A : Type} (F : O.BoundaryOrderedForest seeds order)
    (value : W → A) (add : A → A → A) (evaluate : Coeff → A)
    (hAdd : ∀ u v, evaluate (plus u v) = add (evaluate u) (evaluate v))
    (input : Coeff) (prior : List Coeff)
    (hSeeds : seeds.map value = prior.map evaluate)
    (hRows : order.map (value ∘ Subtype.val) =
      (labels plus input (scheduleShifts prior input F.parents)).map evaluate) :
    order.map (fun v => add (value v.val) (value (O.parent v))) =
      (colours plus input (scheduleShifts prior input F.parents)).map evaluate := by
  have hN : prior.length = seeds.length := by
    simpa only [List.length_map] using congrArg List.length hSeeds.symm
  have h := scheduled_colours_eq_edge_sums (prior := prior) (input := input) (hN.symm ▸ F.parents_valid)
  rw [map_endpoint_sums]
  change List.zipWith add (order.map (value ∘ Subtype.val)) (order.map (value ∘ O.parent)) = _
  rw [F.parent_values value (evaluate root), hRows, h, List.map_append, List.map_map, hSeeds, hRows,
    ← List.map_append, List.map_zipWith, List.zipWith_map]
  simp only [List.getElem?_map, Option.getD_map, hAdd]
  rw [List.zipWith_map_right]

end BoundaryOrderedForest

end HarmoniousTrees.RootedOrientation
