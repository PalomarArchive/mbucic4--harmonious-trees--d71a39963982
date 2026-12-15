module

public import HarmoniousTrees.TwoChainBlocks
public import HarmoniousTrees.TwoChainForest
public import HarmoniousTrees.BoundaryOrderedForest

@[expose] public section

/-! Attach the forms of each signed forest and each one- or two-tree group to its vertices. -/

namespace HarmoniousTrees.RootedOrientation

open RootedChains TwoRootedChains

variable {W : Type*} {H : SimpleGraph W} {p : W} {O : RootedOrientation H p}

private theorem values_of_zip {A B : Type*} (xs : List A) (ys : List B) (hlen : xs.length = ys.length)
    (value : A → B) (h : ∀ r ∈ xs.zip ys, value r.1 = r.2) : xs.map value = ys := by
  have hs : ((xs.zip ys).map Prod.fst).map value = (xs.zip ys).map Prod.snd := by
    rw [List.map_map]
    exact List.map_congr_left h
  rwa [List.map_fst_zip hlen.le, List.map_snd_zip hlen.ge] at hs

/-- A forest with its earlier boundary vertices labelled by positive magnitudes of one sign. -/
structure SignedForest (O : RootedOrientation H p) where
  seeds : List W
  order : List {x : W // x ≠ p}
  parentOrder : O.BoundaryOrderedForest seeds order
  multiples : List ℕ
  length_eq : multiples.length = seeds.length
  positive : ∀ m ∈ multiples, 0 < m

namespace SignedForest

variable (F : O.SignedForest)

def plan : ForestPlan where
  multiples := F.multiples
  shifts := scheduleShifts (forestParents F.multiples) start F.parentOrder.parents
  positive := F.positive
  valid := scheduleShifts_earlier (by simpa [forestParents, F.length_eq] using F.parentOrder.parents_valid) (fun _ h => h)

@[simp] theorem shifts_length : F.plan.shifts.length = F.order.length := by
  simp [plan, scheduleShifts_length, BoundaryOrderedForest.parents]

def entries (side : Bool) (scale : ℤ) : List ({x : W // x ≠ p} × ForkForm) :=
  F.order.zip (F.plan.rows.map (forestForm side scale))

@[simp] theorem entries_keys (side : Bool) (scale : ℤ) : (F.entries side scale).map Prod.fst = F.order :=
  List.map_fst_zip (by simp [ForestPlan.rows])

theorem values (side : Bool) (scale : ℤ) (value : W → ForkForm)
    (hEntries : ∀ r ∈ F.entries side scale, value r.1.val = r.2) :
    F.order.map (value ∘ Subtype.val) = F.plan.rows.map (forestForm side scale) :=
  values_of_zip _ _ (by simp [ForestPlan.rows]) _ hEntries

theorem edge_values (side : Bool) (scale : ℤ) (value : W → ForkForm)
    (hSeeds : F.seeds.map value = (forestParents F.multiples).map (forestForm side scale))
    (hEntries : ∀ r ∈ F.entries side scale, value r.1.val = r.2) :
    F.order.map (fun v => forkAdd (value v.val) (value (O.parent v))) =
      (colours plus start F.plan.shifts).map (forestForm side scale) :=
  F.parentOrder.mapped_chain_colours value forkAdd _ (forest_form_add side scale) start _ hSeeds
    (F.values side scale value hEntries)

end SignedForest

/-- A subtree ordered after its own root. -/
structure ChainTree (O : RootedOrientation H p) where
  center : {x : W // x ≠ p}
  order : List {x : W // x ≠ p}
  parentOrder : O.OrderedForest [center] order

namespace ChainTree

variable (T : O.ChainTree)

def shifts : List Coeff := scheduleShifts [root] start T.parentOrder.parents

theorem shifts_valid : EarlierParents [root] start T.shifts :=
  scheduleShifts_earlier T.parentOrder.parents_valid (fun _ h => h)

@[simp] theorem shifts_length : T.shifts.length = T.order.length := by
  simp [shifts, scheduleShifts_length, OrderedForest.parents]

def entries (f : Coeff → ForkForm) : List ({x : W // x ≠ p} × ForkForm) :=
  T.order.zip ((labels plus start T.shifts).map f)

@[simp] theorem entries_keys (f : Coeff → ForkForm) : (T.entries f).map Prod.fst = T.order :=
  List.map_fst_zip (by simp)

theorem values (f : Coeff → ForkForm) (value : W → ForkForm)
    (hEntries : ∀ r ∈ T.entries f, value r.1.val = r.2) :
    T.order.map (value ∘ Subtype.val) = (labels plus start T.shifts).map f :=
  values_of_zip _ _ (by simp) _ hEntries

theorem edge_values (f : Coeff → ForkForm) (hAdd : ∀ u v, f (plus u v) = forkAdd (f u) (f v))
    (value : W → ForkForm) (hCenter : value T.center.val = f root)
    (hEntries : ∀ r ∈ T.entries f, value r.1.val = r.2) :
    T.order.map (fun v => forkAdd (value v.val) (value (O.parent v))) = (colours plus start T.shifts).map f :=
  T.parentOrder.mapped_chain_colours value forkAdd f hAdd start [root] (by simp [hCenter]) (T.values f value hEntries)

end ChainTree

/-- A group has a first tree and may have a second tree. At least one has a proper descendant. -/
structure ChainGroup (O : RootedOrientation H p) where
  first : O.ChainTree
  second : Option O.ChainTree
  nontrivial : first.order ++ (second.map ChainTree.order).getD [] ≠ []

namespace ChainGroup

variable (T : O.ChainGroup)

def plan : GroupPlan where
  two := T.second.isSome
  first := T.first.shifts
  second := (T.second.map ChainTree.shifts).getD []
  firstValid := T.first.shifts_valid
  secondValid := by cases h : T.second with | none => trivial | some b => exact b.shifts_valid
  oneTree := by cases h : T.second <;> simp
  nonempty := by
    intro h
    apply T.nontrivial
    have h₀ := congrArg List.length h
    cases h₂ : T.second with
    | none => simpa [h₂, ← List.length_eq_zero_iff] using h₀
    | some b => simpa [h₂, ← List.length_eq_zero_iff] using h₀

def roots : List {x : W // x ≠ p} := T.first.center :: (T.second.toList.map ChainTree.center)

def proper : List {x : W // x ≠ p} := T.first.order ++ (T.second.map ChainTree.order).getD []

def firstForm (f : RawRow → ForkForm) : Coeff → ForkForm := f ∘ rawFirst

def secondForm (side : Bool) (f : RawRow → ForkForm) : Coeff → ForkForm :=
  f ∘ rawSecond T.plan.x (T.plan.epsilon side)

def rootEntries (side : Bool) (f : RawRow → ForkForm) : List ({x : W // x ≠ p} × ForkForm) :=
  (T.first.center, firstForm f root) :: T.second.toList.map (fun b => (b.center, T.secondForm side f root))

def properEntries (side : Bool) (f : RawRow → ForkForm) : List ({x : W // x ≠ p} × ForkForm) :=
  T.first.entries (firstForm f) ++ (T.second.map (fun b => b.entries (T.secondForm side f))).getD []

@[simp] theorem rootEntries_keys (side : Bool) (f : RawRow → ForkForm) :
    (T.rootEntries side f).map Prod.fst = T.roots := by
  cases h : T.second <;> simp [rootEntries, roots, h]

@[simp] theorem properEntries_keys (side : Bool) (f : RawRow → ForkForm) :
    (T.properEntries side f).map Prod.fst = T.proper := by
  cases h : T.second <;> simp [properEntries, proper, h]

theorem root_values (side : Bool) (f : RawRow → ForkForm) (value : W → ForkForm)
    (hEntries : ∀ r ∈ T.rootEntries side f, value r.1.val = r.2) :
    T.roots.map (value ∘ Subtype.val) = (T.plan.roots side).map f := by
  have hF : value T.first.center.val = firstForm f root :=
    hEntries (T.first.center, firstForm f root) List.mem_cons_self
  cases h : T.second with
  | none => simp [roots, GroupPlan.roots, plan, h, hF, firstForm]
  | some b =>
    have hS : value b.center.val = T.secondForm side f root :=
      hEntries (b.center, T.secondForm side f root) (by simp [rootEntries, h])
    simp [roots, GroupPlan.roots, plan, h, hF, hS, firstForm, secondForm]

theorem proper_values (side : Bool) (f : RawRow → ForkForm) (value : W → ForkForm)
    (hEntries : ∀ r ∈ T.properEntries side f, value r.1.val = r.2) :
    T.proper.map (value ∘ Subtype.val) = (T.plan.chainRows side).map f := by
  have hFirst := T.first.values (firstForm f) value
    (fun r hr => hEntries r (List.mem_append_left _ hr))
  cases h : T.second with
  | none => simpa [proper, GroupPlan.chainRows, plan, h, firstForm, labels] using hFirst
  | some b =>
    have hSecond := b.values (T.secondForm side f) value (fun r hr =>
      hEntries r (List.mem_append_right _ (by simpa [h] using hr)))
    simpa [proper, GroupPlan.chainRows, plan, h, firstForm, secondForm] using congrArg₂ List.append hFirst hSecond

theorem root_edge_values (side : Bool) (scale : ℤ) (f : RawRow → ForkForm) (value : W → ForkForm)
    (hEntries : ∀ r ∈ T.rootEntries side f, value r.1.val = r.2)
    (hParentValues : T.roots.map (value ∘ O.parent) = (T.plan.rootShifts side).map (axisForm scale)) :
    T.roots.map (fun w => forkAdd (value w.val) (value (O.parent w))) = T.plan.rootColours side scale f := by
  rw [map_endpoint_sums]
  exact congrArg₂ (List.zipWith forkAdd) (T.root_values side f value hEntries) hParentValues

theorem proper_edge_values (side : Bool) (f : RawRow → ForkForm)
    (hAdd : ∀ u v, f (rawAdd u v) = forkAdd (f u) (f v)) (value : W → ForkForm)
    (hRoots : ∀ r ∈ T.rootEntries side f, value r.1.val = r.2)
    (hEntries : ∀ r ∈ T.properEntries side f, value r.1.val = r.2) :
    T.proper.map (fun w => forkAdd (value w.val) (value (O.parent w))) = T.plan.blockColours side f := by
  have hF : value T.first.center.val = firstForm f root :=
    hRoots (T.first.center, firstForm f root) List.mem_cons_self
  have hFirst := T.first.edge_values (firstForm f) (fun u v => by rw [firstForm, Function.comp_apply, raw_first_add]; exact hAdd _ _)
    value hF (fun r hr => hEntries r (List.mem_append_left _ hr))
  cases h : T.second with
  | none => simpa [proper, GroupPlan.blockColours, plan, h, firstForm, colours] using hFirst
  | some b =>
    have hS : value b.center.val = T.secondForm side f root :=
      hRoots (b.center, T.secondForm side f root) (by simp [rootEntries, h])
    have hSecond := b.edge_values (T.secondForm side f) (fun u v => by
      rw [secondForm, Function.comp_apply, raw_second_add]
      exact hAdd _ _) value hS (fun r hr => hEntries r (List.mem_append_right _ (by simpa [h] using hr)))
    simpa [proper, GroupPlan.blockColours, plan, h, firstForm, secondForm] using
      congrArg₂ List.append hFirst hSecond

end ChainGroup

end HarmoniousTrees.RootedOrientation
