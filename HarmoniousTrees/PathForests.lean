module

public import HarmoniousTrees.BranchSchedule

@[expose] public section

/-!
Processing one forest at each vertex of a distinguished path preserves the
independence of the running label and the current path vertex.
-/

namespace HarmoniousTrees.RootedChains

def rebase (p x u : Coeff) : Coeff :=
  (u.1 * x.1 + u.2 * p.1, u.1 * x.2 + u.2 * p.2)

@[simp] theorem rebase_root (p x : Coeff) : rebase p x root = p := by simp [rebase, root]

@[simp] theorem rebase_start (p x : Coeff) : rebase p x start = x := by simp [rebase, start]

theorem rebase_add (p x u v : Coeff) : rebase p x (plus u v) = plus (rebase p x u) (rebase p x v) := by
  apply Prod.ext <;> simp only [rebase, plus] <;> ring

theorem rebase_linear (p x u : Coeff) :
    asLinear (rebase p x u) = combine u.2 u.1 (asLinear p) (asLinear x) := by
  apply Prod.ext <;> simp [rebase, combine, asLinear, add_comm]

theorem rebase_output (p x : Coeff) (sides : List Coeff) :
    output plus x (sides.map (rebase p x)) = rebase p x (output plus start sides) := by
  simpa only [rebase_start] using map_chain_output plus plus (rebase p x) (rebase_add p x) start sides

theorem rebase_labels (p x : Coeff) (sides : List Coeff) :
    labels plus x (sides.map (rebase p x)) = (labels plus start sides).map (rebase p x) := by
  simpa only [rebase_start] using map_chain_labels plus plus (rebase p x) (rebase_add p x) start sides

theorem rebase_colours (p x : Coeff) (sides : List Coeff) :
    colours plus x (sides.map (rebase p x)) = (colours plus start sides).map (rebase p x) := by
  simpa only [rebase_start] using map_chain_colours plus plus (rebase p x) (rebase_add p x) start sides

theorem rebase_earlier (f : Coeff → Coeff) (hAdd : ∀ u v, f (plus u v) = plus (f u) (f v))
    (p : Coeff) (seen shifts : List Coeff) (h : EarlierParents seen p shifts) :
    EarlierParents (seen.map f) (f p) (shifts.map f) := by
  induction shifts generalizing seen p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hMem, hRest⟩ := h
    simp only [List.map_cons, EarlierParents, ← hAdd]
    exact ⟨List.mem_map_of_mem hMem, ih (plus p x) (p :: seen) hRest⟩

private theorem earlier_mono (p : Coeff) (seen more shifts : List Coeff)
    (hIncl : ∀ x ∈ seen, x ∈ more) (h : EarlierParents seen p shifts) :
    EarlierParents more p shifts := by
  induction shifts generalizing seen more p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hMem, hRest⟩ := h
    exact ⟨hIncl x hMem, ih _ _ _ (fun w hw => (List.mem_cons.mp hw).elim
      (fun he => he ▸ List.mem_cons_self) (fun h => List.mem_cons_of_mem _ (hIncl w h))) hRest⟩

theorem side_output_det (p x : Coeff) (sides : List Coeff) :
    det (asLinear p) (asLinear (output plus x (sides.map (rebase p x)))) =
      (output plus start sides).1 * det (asLinear p) (asLinear x) := by
  rw [rebase_output, rebase_linear, det_process_sides]

def pathForestShifts (p x : Coeff) (terminal : List Coeff) : List (List Coeff) → List Coeff
  | [] => terminal.map (rebase p x)
  | sides :: rest =>
    let shifted := sides.map (rebase p x)
    let q := output plus x shifted
    (shifted ++ [p]) ++ pathForestShifts q (plus q p) terminal rest

def pathForestParent (p x : Coeff) : List (List Coeff) → Coeff
  | [] => p
  | sides :: rest =>
    let q := output plus x (sides.map (rebase p x))
    pathForestParent q (plus q p) rest

theorem pathForest_det_ne (p x : Coeff) (terminal : List Coeff) (earlier : List (List Coeff))
    (h : det (asLinear p) (asLinear x) ≠ 0) :
    det (asLinear (pathForestParent p x earlier))
      (asLinear (output plus x (pathForestShifts p x terminal earlier))) ≠ 0 := by
  induction earlier generalizing p x with
  | nil =>
    rw [pathForestParent, pathForestShifts, side_output_det]
    exact mul_ne_zero (by exact_mod_cast Nat.ne_of_gt (forest_output_positive_input terminal)) h
  | cons sides rest ih =>
    let q := output plus x (sides.map (rebase p x))
    have hSide : det (asLinear p) (asLinear q) ≠ 0 := by
      unfold q
      rw [side_output_det]
      exact mul_ne_zero (by exact_mod_cast Nat.ne_of_gt (forest_output_positive_input sides)) h
    have hAdvance : det (asLinear q) (asLinear (plus q p)) ≠ 0 := by
      rw [show asLinear (plus q p) = combine 1 1 (asLinear q) (asLinear p) by
        apply Prod.ext <;> simp [asLinear, combine, plus], det_advance]
      exact neg_ne_zero.mpr hSide
    simpa only [pathForestParent, pathForestShifts, chain_output_append, output, q] using ih q (plus q p) hAdvance

theorem pathForest_parent_mem (p x : Coeff) (terminal : List Coeff) (earlier : List (List Coeff)) :
    pathForestParent p x earlier ∈ p :: labels plus x (pathForestShifts p x terminal earlier) := by
  induction earlier generalizing p x with
  | nil => exact List.mem_cons_self
  | cons sides rest ih =>
    let q := output plus x (sides.map (rebase p x))
    apply List.mem_cons_of_mem
    simp only [pathForestParent, pathForestShifts, chain_labels_append, chain_output_append, labels, output]
    rw [List.append_assoc]
    exact List.mem_append_right _ (ih q (plus q p))

theorem pathForest_earlier (p x : Coeff) (seen terminal : List Coeff) (earlier : List (List Coeff))
    (hp : p ∈ seen) (ht : EarlierParents [root] start terminal)
    (hs : ∀ sides ∈ earlier, EarlierParents [root] start sides) :
    EarlierParents seen x (pathForestShifts p x terminal earlier) := by
  have hSide (p x : Coeff) (seen sides : List Coeff)
      (hp : p ∈ seen) (h : EarlierParents [root] start sides) :
      EarlierParents seen x (sides.map (rebase p x)) := by
    have hMap := rebase_earlier _ (rebase_add p x) start [root] sides h
    simp only [List.map_cons, List.map_nil, rebase_root, rebase_start] at hMap
    apply earlier_mono _ [p] _ _ _ hMap
    intro u hu
    exact List.mem_singleton.mp hu ▸ hp
  induction earlier generalizing p x seen with
  | nil => exact hSide _ _ _ _ hp ht
  | cons sides rest ih =>
    let shifted := sides.map (rebase p x)
    let q := output plus x shifted
    have hLeft := hSide p x seen sides hp (hs _ List.mem_cons_self)
    have hPrefix : EarlierParents seen x (shifted ++ [p]) := by
      apply earlier_parents_append _ _ _ _ hLeft
      exact ⟨List.mem_append_right _ hp, trivial⟩
    apply earlier_parents_append _ _ _ _ hPrefix
    have hSeen : q ∈ (labels plus x (shifted ++ [p])).reverse ++ seen := by
      apply List.mem_append_left
      apply List.mem_reverse.mpr
      rw [chain_labels_append]
      exact List.mem_append_right _ List.mem_cons_self
    rw [chain_output_append]
    exact ih q (plus q p) _ hSeen (fun z hz => hs z (List.mem_cons_of_mem _ hz))

end HarmoniousTrees.RootedChains
