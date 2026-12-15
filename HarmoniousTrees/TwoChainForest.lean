module

public import HarmoniousTrees.IndexedForest
public import HarmoniousTrees.RemainingGraphCertificates

@[expose] public section

/-! Evaluate the colours of a parent-ordered forest after an additive change of forms. -/

namespace HarmoniousTrees.RootedOrientation

open RootedChains TwoRootedChains

variable {W : Type*} {H : SimpleGraph W} {p : W} {O : RootedOrientation H p}

/-- Reuse the chronological forest construction with a boundary of nonroot vertices. -/
def IndexedForest.ordered {seeds : List {x : W // x ≠ p}} {region : Set {x : W // x ≠ p}} {n : ℕ}
    (C : O.IndexedForest (seeds.map Subtype.val) region n) :
    O.OrderedForest seeds (List.ofFn fun i => (C.vertex i).val) where
  parentIndex i := C.parentIndex ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩
  earlier i := by simpa only [List.length_map] using
    C.parentEarlier ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩
  parentActual i := by
    let j : Fin n := ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩
    have h := C.parentActual j
    have hBound : C.parentIndex j < (seeds ++ List.ofFn (fun i => (C.vertex i).val)).length := by
      have hEarlier := C.parentEarlier j
      simp only [List.length_map] at hEarlier
      simp only [List.length_append, List.length_ofFn]
      exact hEarlier.trans_le (Nat.add_le_add_left j.isLt.le _)
    change ((seeds.map Subtype.val) ++ List.ofFn (Subtype.val ∘ fun i => (C.vertex i).val))[C.parentIndex j]? = _ at h
    rw [← List.map_ofFn, ← List.map_append, List.getElem?_map, List.getElem?_eq_getElem hBound] at h
    rw [List.getElem_ofFn]
    exact (Option.some.inj h).symm

namespace OrderedForest

variable {seeds order : List {v : W // v ≠ p}}

/-- The actual forest colours follow the additive images of the computed shifts, provided the
fixed boundary and forest vertices have their computed values. -/
theorem mapped_chain_colours {A : Type} (F : O.OrderedForest seeds order)
    (value : W → A) (add : A → A → A) (evaluate : Coeff → A)
    (hAdd : ∀ u v, evaluate (plus u v) = add (evaluate u) (evaluate v))
    (input : Coeff) (prior : List Coeff)
    (hSeeds : seeds.map (value ∘ Subtype.val) = prior.map evaluate)
    (hRows : order.map (value ∘ Subtype.val) =
      (labels plus input (scheduleShifts prior input F.parents)).map evaluate) :
    order.map (fun v => add (value v.val) (value (O.parent v))) =
      (colours plus input (scheduleShifts prior input F.parents)).map evaluate := by
  have hN : prior.length = seeds.length := by
    simpa only [List.length_map] using congrArg List.length hSeeds.symm
  have h := scheduled_colours_eq_edge_sums (prior := prior) (input := input) (hN.symm ▸ F.parents_valid)
  rw [map_endpoint_sums]
  change List.zipWith add (order.map (value ∘ Subtype.val)) (order.map (value ∘ O.parent)) = _
  rw [F.parent_values value (evaluate root), hRows, h, List.map_append, hSeeds, hRows,
    ← List.map_append, List.map_zipWith, List.zipWith_map]
  simp only [List.getElem?_map, Option.getD_map, hAdd]
  rw [List.zipWith_map_right]

end OrderedForest

end HarmoniousTrees.RootedOrientation
