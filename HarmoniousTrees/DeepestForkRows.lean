module

public import HarmoniousTrees.DeepestForkSchedule

@[expose] public section

/-!
Graph incidences and coefficient rows for the retained path and its side
forests in the deepest-fork construction.
-/

namespace HarmoniousTrees.RootedOrientation

open RootedChains SpineRows

namespace PathRows

variable {α : Type*}

structure Block (α : Type*) where
  center : α
  rows : List (Row α)
  shifts : List Coeff
  shiftEq : rows.map Row.shift = shifts
  labelEq : rows.map Row.label = labels plus start shifts

def Block.entries (B : Block α) : List (α × Coeff) :=
  (B.center, RootedChains.root) :: B.rows.map Row.childEntry

def Block.Actual (B : Block α) (childOf : α → α → Prop) : Prop :=
  ∀ row ∈ B.rows, childOf row.child row.parent ∧ row.parentEntry ∈ B.entries

def Row.relabel (p x : Coeff) (row : Row α) : Row α :=
  ⟨row.child, row.parent, rebase p x row.label, rebase p x row.shift⟩

def Block.relabelled (B : Block α) (p x : Coeff) : List (Row α) :=
  B.rows.map (Row.relabel p x)

theorem Block.relabelled_shifts (B : Block α) (p x : Coeff) :
    (B.relabelled p x).map Row.shift = B.shifts.map (rebase p x) := by
  unfold Block.relabelled
  rw [List.map_map, ← B.shiftEq, List.map_map]
  rfl

theorem Block.relabelled_labels (B : Block α) (p x : Coeff) :
    (B.relabelled p x).map Row.label = labels plus x (B.shifts.map (rebase p x)) := by
  rw [rebase_labels, ← B.labelEq, Block.relabelled, List.map_map, List.map_map]
  rfl

theorem Block.relabelled_children (B : Block α) (p x : Coeff) :
    (B.relabelled p x).map Row.child = B.rows.map Row.child := by
  rw [Block.relabelled, List.map_map]
  rfl

theorem Block.relabelled_actual {childOf : α → α → Prop} {B : Block α}
    (h : B.Actual childOf) (p x : Coeff) {row : Row α} (hr : row ∈ B.relabelled p x) :
    childOf row.child row.parent ∧
      row.parentEntry ∈ (B.center, p) :: (B.relabelled p x).map Row.childEntry := by
  obtain ⟨r, hMem, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hEdge, hParent⟩ := h r hMem
  refine ⟨hEdge, ?_⟩
  have hMap := List.mem_map_of_mem (f := fun entry : α × Coeff => (entry.1, rebase p x entry.2)) hParent
  simpa only [Block.entries, List.map_cons, rebase_root, Block.relabelled, List.map_map,
    Function.comp_def, Row.childEntry, Row.parentEntry, Row.relabel] using hMap

def terminal (B : Block α) : List (Block α) → Block α
  | [] => B
  | C :: rest => terminal C rest

def preceding (B : Block α) : List (Block α) → List (List Coeff)
  | [] => []
  | C :: rest => B.shifts :: preceding C rest

def rows (B : Block α) (p x : Coeff) : List (Block α) → List (Row α)
  | [] => B.relabelled p x
  | C :: rest =>
    let q := output plus x (B.shifts.map (rebase p x))
    B.relabelled p x ++ ⟨C.center, B.center, q, p⟩ :: rows C q (plus q p) rest

def entries (B : Block α) (p x : Coeff) (rest : List (Block α)) : List (α × Coeff) :=
  (B.center, p) :: (rows B p x rest).map Row.childEntry

def Actual (childOf : α → α → Prop) (B : Block α) : List (Block α) → Prop
  | [] => B.Actual childOf
  | C :: rest => B.Actual childOf ∧ childOf C.center B.center ∧ Actual childOf C rest

theorem rows_shifts (B : Block α) (p x : Coeff) (rest : List (Block α)) :
    (rows B p x rest).map Row.shift =
      pathForestShifts p x (terminal B rest).shifts (preceding B rest) := by
  induction rest generalizing B p x with
  | nil => exact B.relabelled_shifts p x
  | cons C rest ih =>
    simp only [rows, List.map_append, List.map_cons, B.relabelled_shifts, ih, terminal, preceding,
      pathForestShifts, List.append_assoc, List.singleton_append]

theorem rows_labels (B : Block α) (p x : Coeff) (rest : List (Block α)) :
    (rows B p x rest).map Row.label =
      labels plus x (pathForestShifts p x (terminal B rest).shifts (preceding B rest)) := by
  induction rest generalizing B p x with
  | nil => exact B.relabelled_labels p x
  | cons C rest ih =>
    simp only [rows, List.map_append, List.map_cons, B.relabelled_labels, ih, terminal, preceding,
      pathForestShifts, chain_labels_append, labels, List.append_assoc, List.singleton_append]

theorem rows_children (B : Block α) (p x : Coeff) (rest : List (Block α)) :
    B.center :: (rows B p x rest).map Row.child =
      ((B :: rest).map (fun C => C.center :: C.rows.map Row.child)).flatten := by
  induction rest generalizing B p x with
  | nil => simp only [rows, B.relabelled_children, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil]
  | cons C rest ih =>
    simp only [rows, List.map_append, List.map_cons, B.relabelled_children, List.flatten_cons,
      List.cons_append]
    have h := ih C (output plus x (B.shifts.map (rebase p x)))
      (plus (output plus x (B.shifts.map (rebase p x))) p)
    rw [List.map_cons, List.flatten_cons, List.cons_append] at h
    exact congrArg (fun l => B.center :: (B.rows.map Row.child ++ l)) h

theorem rows_actual {childOf : α → α → Prop} (B : Block α) (p x : Coeff) (rest : List (Block α))
    (h : Actual childOf B rest) {row : Row α} (hr : row ∈ rows B p x rest) :
    childOf row.child row.parent ∧ row.parentEntry ∈ entries B p x rest := by
  induction rest generalizing B p x with
  | nil => exact B.relabelled_actual h p x hr
  | cons C rest ih =>
    obtain ⟨hB, hStep, hC⟩ := h
    rw [rows, List.mem_append, List.mem_cons] at hr
    rcases hr with hLeft | rfl | hRight
    · obtain ⟨hEdge, hParent⟩ := B.relabelled_actual hB p x hLeft
      refine ⟨hEdge, ?_⟩
      rw [entries, rows, List.map_append, ← List.cons_append]
      exact List.mem_append_left _ hParent
    · exact ⟨hStep, List.mem_cons_self⟩
    · let q := output plus x (B.shifts.map (rebase p x))
      obtain ⟨hEdge, hParent⟩ := ih C q (plus q p) hC hRight
      refine ⟨hEdge, List.mem_cons_of_mem _ ?_⟩
      rw [rows, List.map_append, List.map_cons]
      exact List.mem_append_right _ hParent

theorem terminal_entry (B : Block α) (p x : Coeff) (rest : List (Block α)) :
    ((terminal B rest).center, pathForestParent p x (preceding B rest)) ∈ entries B p x rest := by
  induction rest generalizing B p x with
  | nil => exact List.mem_cons_self
  | cons C rest ih =>
    apply List.mem_cons_of_mem
    rw [rows, List.map_append, List.map_cons]
    apply List.mem_append_right
    exact ih C _ _

theorem actual_ofFn (childOf : α → α → Prop) {n : ℕ} (block : Fin (n + 1) → Block α)
    (hLocal : ∀ i, (block i).Actual childOf)
    (hStep : ∀ i : Fin n, childOf (block i.succ).center (block i.castSucc).center) :
    Actual childOf (block 0) (List.ofFn (fun i : Fin n => block i.succ)) := by
  induction n with
  | zero => simpa only [List.ofFn_zero, Actual] using hLocal 0
  | succ n ih =>
    rw [List.ofFn_succ, Actual]
    exact ⟨hLocal 0, hStep 0, ih (block ∘ Fin.succ)
      (fun i => hLocal i.succ) (fun i => hStep i.succ)⟩

theorem preceding_ofFn {n : ℕ} (block : Fin (n + 1) → Block α) :
    preceding (block 0) (List.ofFn (fun i : Fin n => block i.succ)) =
      List.ofFn (fun i : Fin n => (block i.castSucc).shifts) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.ofFn_succ, preceding]
    exact congrArg (List.cons (block 0).shifts) (ih (block ∘ Fin.succ))

theorem terminal_ofFn {n : ℕ} (block : Fin (n + 1) → Block α) :
    terminal (block 0) (List.ofFn (fun i : Fin n => block i.succ)) = block (Fin.last n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, terminal]
    exact ih (block ∘ Fin.succ)

end PathRows

variable {V : Type*} {G : SimpleGraph V} {g : V} {O : RootedOrientation G g} {b : O.Branch}

namespace ParentRegion.Indexed

open PathRows

variable {R : O.ParentRegion b} {n : ℕ}

def graphBlock (C : R.Indexed n) : PathRows.Block (O.BranchVertex b) where
  center := R.center
  rows := List.ofFn (fun i : Fin n =>
    ⟨(C.vertex i.succ).val, (C.vertex (C.parentIndex i)).val,
      C.coeffAt i.succ, C.coeffAt (C.parentIndex i)⟩)
  shifts := C.shifts
  shiftEq := by simpa only [List.map_ofFn, Function.comp_def] using C.shifts_in_order
  labelEq := by simpa only [List.map_ofFn, Function.comp_def] using C.properCoefficients_in_order

theorem graphBlock_entry (C : R.Indexed n) (i : Fin (n + 1)) :
    ((C.vertex i).val, C.coeffAt i) ∈ C.graphBlock.entries := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [C.first, C.coeffAt_root]
    exact List.mem_cons_self
  · apply List.mem_cons_of_mem
    rw [graphBlock, List.map_ofFn]
    exact List.mem_ofFn.mpr ⟨j, rfl⟩

theorem graphBlock_actual (C : R.Indexed n) : C.graphBlock.Actual O.ChildOf := by
  intro row hRow
  unfold graphBlock at hRow
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hRow
  exact ⟨C.parentActual i, C.graphBlock_entry (C.parentIndex i)⟩

theorem graphBlock_vertices (C : R.Indexed n) :
    C.graphBlock.center :: C.graphBlock.rows.map Row.child = List.ofFn (fun i => (C.vertex i).val) := by
  rw [List.ofFn_succ]
  change R.center :: _ = (C.vertex 0).val :: _
  rw [C.first]
  simp only [graphBlock, List.map_ofFn, Function.comp_def, ParentRegion.rootVertex]

end ParentRegion.Indexed

namespace DeepestForkChart.Schedules

open PathRows

variable {D : O.DeepestForkChart b}

noncomputable def block (S : D.Schedules) (i : Fin (D.path.length + 1)) :
    PathRows.Block (O.BranchVertex b) :=
  (S.side i).graphBlock

noncomputable def laterBlocks (S : D.Schedules) : List (PathRows.Block (O.BranchVertex b)) :=
  List.ofFn (fun i : Fin D.path.length => S.block i.succ)

noncomputable def retainedRows (S : D.Schedules) : List (Row (O.BranchVertex b)) :=
  PathRows.rows (S.block 0) RootedChains.root start S.laterBlocks

noncomputable def retainedEntries (S : D.Schedules) : List (O.BranchVertex b × Coeff) :=
  PathRows.entries (S.block 0) RootedChains.root start S.laterBlocks

theorem retainedRows_shifts (S : D.Schedules) :
    S.retainedRows.map Row.shift = S.retainedShifts := by
  unfold retainedRows retainedShifts
  rw [PathRows.rows_shifts, laterBlocks, PathRows.preceding_ofFn, PathRows.terminal_ofFn]
  rfl

theorem retainedRows_labels (S : D.Schedules) :
    S.retainedRows.map Row.label = labels plus start S.retainedShifts := by
  unfold retainedRows retainedShifts
  rw [PathRows.rows_labels, laterBlocks, PathRows.preceding_ofFn, PathRows.terminal_ofFn]
  rfl

theorem retainedEntries_coeffs (S : D.Schedules) :
    S.retainedEntries.map Prod.snd = RootedChains.root :: labels plus start S.retainedShifts := by
  unfold retainedEntries PathRows.entries
  rw [List.map_cons, List.map_map]
  exact congrArg (List.cons RootedChains.root) S.retainedRows_labels

theorem retainedEntries_cover (S : D.Schedules) :
    S.retainedEntries.map Prod.fst = S.retainedVertices := by
  unfold retainedEntries PathRows.entries
  rw [List.map_cons, List.map_map]
  change (S.block 0).center :: S.retainedRows.map Row.child = S.retainedVertices
  rw [retainedRows, PathRows.rows_children]
  unfold retainedVertices
  have h : S.block 0 :: S.laterBlocks = List.ofFn S.block := by
    rw [laterBlocks, List.ofFn_succ]
  rw [h, List.map_ofFn]
  apply congrArg (List.flatten ∘ List.ofFn)
  funext i
  exact (S.side i).graphBlock_vertices

theorem retainedEntries_p (S : D.Schedules) : (D.p, S.pCoefficient) ∈ S.retainedEntries := by
  have hm := PathRows.terminal_entry (S.block 0) RootedChains.root start S.laterBlocks
  rw [laterBlocks, PathRows.preceding_ofFn, PathRows.terminal_ofFn] at hm
  change (D.path.vertex (Fin.last D.path.length), S.pCoefficient) ∈ S.retainedEntries at hm
  rwa [D.path.last] at hm

theorem retainedEntries_root (S : D.Schedules) :
    (O.branchRoot b, RootedChains.root) ∈ S.retainedEntries := by
  have h : (S.block 0).center = O.branchRoot b := D.path.first
  rw [← h]
  exact List.mem_cons_self

private theorem colours_zip (x : Coeff) (shifts : List Coeff) :
    colours plus x shifts = List.zipWith plus (labels plus x shifts) shifts := by
  induction shifts generalizing x with
  | nil => rfl
  | cons p xs ih => simp [colours, labels, ih]

theorem retainedRows_colours (S : D.Schedules) :
    S.retainedRows.map (fun row => plus row.label row.shift) = colours plus start S.retainedShifts := by
  rw [colours_zip, ← S.retainedRows_labels, ← S.retainedRows_shifts]
  induction S.retainedRows with
  | nil => rfl
  | cons row tail ih => simp only [List.map_cons, List.zipWith_cons_cons, ← ih]

theorem retainedEntries_vertices (S : D.Schedules) :
    O.branchRoot b :: S.retainedRows.map Row.child = S.retainedVertices := by
  rw [← S.retainedEntries_cover, retainedEntries, PathRows.entries, List.map_cons, List.map_map]
  have h : (S.block 0).center = O.branchRoot b := D.path.first
  rw [h]
  rfl

theorem retainedRows_actual (S : D.Schedules) {row : Row (O.BranchVertex b)}
    (hr : row ∈ S.retainedRows) :
    O.ChildOf row.child row.parent ∧ row.parentEntry ∈ S.retainedEntries ∧ row.childEntry ∈ S.retainedEntries := by
  have hActual := PathRows.actual_ofFn O.ChildOf S.block
    (fun i => (S.side i).graphBlock_actual) (fun i => D.path.step i)
  obtain ⟨hEdge, hParent⟩ := PathRows.rows_actual (S.block 0) RootedChains.root start S.laterBlocks hActual hr
  exact ⟨hEdge, hParent, List.mem_cons_of_mem _ (List.mem_map_of_mem hr)⟩

end DeepestForkChart.Schedules

end HarmoniousTrees.RootedOrientation
