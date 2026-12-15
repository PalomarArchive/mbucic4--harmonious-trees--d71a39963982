module

public import HarmoniousTrees.TwoHubInteger
public import HarmoniousTrees.LeafMatching

@[expose] public section

/-! Extend an integer two-hub flow along connected induced subgraphs of a tree. -/

namespace HarmoniousTrees

open TwoShift

variable {V : Type*} {G : SimpleGraph V}

private theorem exists_arc_crossing (S : Set V) {a b : V} (path : G.Walk a b)
    (ha : a ∈ S) (hb : b ∉ S) : ∃ v ∈ S, ∃ w ∉ S, G.Adj v w := by
  classical
  induction path with
  | nil => exact (hb ha).elim
  | @cons x y z h p ih =>
    by_cases hy : y ∈ S
    · exact ih hy hb
    · exact ⟨x, ha, y, hy, h⟩

/-- There is a crossing edge from a connected induced subgraph to any larger connected induced
subgraph. The outside endpoint has a unique neighbour in the smaller one. -/
theorem connected_step (hAcyclic : G.IsAcyclic) {base target : Set V}
    (hBase : (G.induce base).Connected) (hTarget : (G.induce target).Connected)
    (hSub : base ⊆ target) (hNot : base ≠ target) :
    ∃ x ∈ target \ base, ∃ y ∈ base, G.Adj x y ∧
      (∀ w ∈ base, G.Adj x w → w = y) ∧ (G.induce (insert x base)).Connected := by
  classical
  have hSome : ∃ p ∈ target, p ∉ base := by
    by_contra! h
    exact hNot (Set.Subset.antisymm hSub h)
  obtain ⟨b, hbTarget, hbBase⟩ := hSome
  let a : base := hBase.nonempty.some
  let start : target := ⟨a.val, hSub a.property⟩
  obtain ⟨p⟩ := hTarget.preconnected start ⟨b, hbTarget⟩
  let liftedBase : Set target := {v | v.val ∈ base}
  obtain ⟨v, hv, w, hw, hvw⟩ := exists_arc_crossing liftedBase p a.property hbBase
  have hAdj : G.Adj w.val v.val := hvw.symm
  have hUnique (a' : V) (ha' : a' ∈ base) (h' : G.Adj w.val a') : a' = v.val := by
    obtain ⟨q, hq⟩ := hBase.exists_isPath ⟨v.val, hv⟩ ⟨a', ha'⟩
    let inclusion := (SimpleGraph.Embedding.induce (G := G) base).toHom
    let q' := q.map inclusion
    have hq' : q'.IsPath := hq.map Subtype.val_injective
    have hAway : w.val ∉ q'.support := by
      intro h
      rw [show q' = q.map inclusion from rfl, SimpleGraph.Walk.support_map] at h
      obtain ⟨s, _, hs⟩ := List.mem_map.mp h
      exact hw (show w.val ∈ base from hs ▸ s.property)
    let p' := SimpleGraph.Walk.cons hAdj q'
    have hp' : p'.IsPath := hq'.cons hAway
    have hEnd : a' ∈ p'.support := p'.end_mem_support
    exact (hAcyclic.eq_snd_of_adj_start hp' h' hEnd).trans (SimpleGraph.Walk.snd_cons q' hAdj)
  have hSingleton : (G.induce ({w.val} : Set V)).Preconnected :=
    (SimpleGraph.IsTree.of_subsingleton : (G.induce ({w.val} : Set V)).IsTree).connected.preconnected
  have hConn := SimpleGraph.connected_induce_union hSingleton hBase.preconnected
    (Set.mem_singleton w.val) hv hAdj
  exact ⟨w.val, ⟨w.property, hw⟩, v.val, hv, hAdj, hUnique, by simpa [Set.singleton_union] using hConn⟩

structure IntegerGraphFlow (G : SimpleGraph V) (used : Set V) (radius : ℤ) where
  label : used → ℤ
  labels_injective : Function.Injective label
  colours_injective : HasDistinctEdgeSums (G.induce used) label
  direction : ℤ → Bool
  flow : BoundedIntegerFlow radius (Set.range label)
    (Set.range (fun e : (G.induce used).edgeSet => edgeSum label e.val)) direction

private def insertVertex (x : V) (used : Set V) : (insert x used : Set V) := ⟨x, Set.mem_insert _ _⟩

private def insertComplementIso (G : SimpleGraph V) {x : V} {used : Set V} (hx : x ∉ used) :
    (G.induce (insert x used)).induce ({insertVertex x used}ᶜ : Set (insert x used : Set V)) ≃g
      G.induce used := by
  let f : {v : (insert x used : Set V) // v ∈ ({insertVertex x used}ᶜ : Set (insert x used : Set V))} → used :=
    fun v => ⟨v.val.val, (Set.mem_insert_iff.mp v.val.property).resolve_left (fun h => v.property (Subtype.ext h))⟩
  let r (v : used) : {w : (insert x used : Set V) // w ∈ ({insertVertex x used}ᶜ : Set (insert x used : Set V))} :=
    ⟨⟨v.val, Set.mem_insert_of_mem _ v.property⟩, fun h => by
      have hv : v.val = x := congrArg Subtype.val h
      exact hx (hv ▸ v.property)⟩
  exact ⟨⟨f, r, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩

/-- Insert a new vertex that has just one earlier neighbour, preserving the old assigned labels. -/
theorem IntegerGraphFlow.attach {used : Set V} {radius P : ℤ} (allocation : IntegerGraphFlow G used radius)
    (hRadius : 0 ≤ radius) {x : V} (hx : x ∉ used) (y : used)
    (hAdj : G.Adj x y.val) (hOnly : ∀ w ∈ used, G.Adj x w → w = y.val)
    (hShift : |allocation.label y| ≤ P) :
    ∃ next : IntegerGraphFlow G (insert x used) (radius + P + 2),
      ∀ w : used, next.label ⟨w.val, Set.mem_insert_of_mem _ w.property⟩ = allocation.label w := by
  classical
  let graph := G.induce (insert x used)
  let node := insertVertex x used
  let pending : Set (insert x used : Set V) := {node}
  let e := insertComplementIso G hx
  let previous := allocation.label ∘ e
  let center : (pendingᶜ : Set (insert x used : Set V)) := e.symm y
  have hCenter : previous center = allocation.label y := congrArg allocation.label (e.apply_symm_apply y)
  have hLeaf (v : pending) : IsLeafAt graph v.val center.val := by
    have he : v.val = node := v.property
    rw [he]
    refine ⟨hAdj, fun w hw => ?_⟩
    apply Subtype.ext
    rcases Set.mem_insert_iff.mp w.property with h | h
    · have hn : w.val ≠ x := (show G.Adj x w.val from hw).ne.symm
      exact (hn h).elim
    · exact hOnly _ h hw
  obtain ⟨row, direction, hRow, hColumn, hFlow⟩ := allocation.flow.insert_shift hRadius hShift
  have hRange : Set.range previous = Set.range allocation.label := by
    rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]
  have hPrevColour (f : (graph.induce pendingᶜ).edgeSet) :
      edgeSum previous f.val = edgeSum allocation.label (e.mapEdgeSet f).val :=
    edgeSum_comp e allocation.label f.val
  have hColourRange : Set.range (fun f : (graph.induce pendingᶜ).edgeSet => edgeSum previous f.val) =
      Set.range (fun f : (G.induce used).edgeSet => edgeSum allocation.label f.val) := by
    simp_rw [hPrevColour]
    change Set.range ((fun f : (G.induce used).edgeSet => edgeSum allocation.label f.val) ∘ e.mapEdgeSet) = _
    exact e.mapEdgeSet.surjective.range_comp _
  have hSubsingleton : Subsingleton pending := ⟨fun u v => Subtype.ext (u.property.trans v.property.symm)⟩
  obtain ⟨label, hInj, hColourInj, hOldValue, hNewValue, hColours⟩ :=
    extend_injective_leaf_labelling pending (fun _ => center) hLeaf previous
      (allocation.labels_injective.comp e.injective) (allocation.colours_injective.comp_iso e) (fun _ => row)
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ => hRange.symm ▸ hRow)
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ f he => by
        change row + previous center = edgeSum previous f.val at he
        rw [hCenter] at he
        exact hColumn (hColourRange ▸ ⟨f, he.symm⟩))
  have hNewRows : Set.range label = insert row (Set.range allocation.label) := by
    ext a
    constructor
    · rintro ⟨v, rfl⟩
      by_cases hv : v ∈ pending
      · exact Set.mem_insert_iff.mpr (Or.inl (hNewValue ⟨v, hv⟩))
      · exact Set.mem_insert_of_mem _ ⟨e ⟨v,hv⟩, (hOldValue ⟨v,hv⟩).symm⟩
    · intro h
      rcases Set.mem_insert_iff.mp h with rfl | ⟨v,hv⟩
      · exact ⟨node, hNewValue ⟨node, rfl⟩⟩
      · exact ⟨(e.symm v).val, (hOldValue (e.symm v)).trans
          ((congrArg allocation.label (e.apply_symm_apply v)).trans hv)⟩
  have hNewColours : Set.range (fun f : graph.edgeSet => edgeSum label f.val) =
      insert (row + allocation.label y) (Set.range (fun f : (G.induce used).edgeSet => edgeSum allocation.label f.val)) := by
    rw [hColours, hColourRange, hCenter]
    ext a
    simp only [Set.mem_union, Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro (h | ⟨_, rfl⟩)
      · exact Or.inr h
      · exact Or.inl rfl
    · rintro (rfl | h)
      · exact Or.inr ⟨⟨node, rfl⟩, rfl⟩
      · exact Or.inl h
  refine ⟨⟨label, hInj, hColourInj, direction, ?_⟩, ?_⟩
  · rwa [hNewRows, hNewColours]
  · intro w
    exact (hOldValue (e.symm w)).trans (congrArg allocation.label (e.apply_symm_apply w))

def IntegerGraphFlow.enlarge {used : Set V} {radius cap : ℤ}
    (allocation : IntegerGraphFlow G used radius) (h : radius ≤ cap) : IntegerGraphFlow G used cap :=
  ⟨allocation.label, allocation.labels_injective, allocation.colours_injective, allocation.direction,
    allocation.flow.enlarge h⟩

@[simp] theorem IntegerGraphFlow.enlarge_label {used : Set V} {radius cap : ℤ}
    (allocation : IntegerGraphFlow G used radius) (h : radius ≤ cap) :
    (allocation.enlarge h).label = allocation.label := rfl

private theorem remaining_after_insert [Finite V] {base target : Set V} (hSub : base ⊆ target)
    {x : V} (hx : x ∈ target \ base) :
    target.ncard - (insert x base).ncard + 1 = target.ncard - base.ncard := by
  have hCard : (insert x base).ncard ≤ target.ncard :=
    Set.ncard_le_ncard (Set.insert_subset_iff.mpr ⟨hx.1, hSub⟩)
  rw [Set.ncard_insert_of_notMem hx.2] at hCard ⊢
  omega

/-- Place the remaining vertices of a connected induced subgraph in a parent-before-child
order. The radius may grow by a factor of four at each step. -/
theorem IntegerGraphFlow.extend_connected [Finite V] (hAcyclic : G.IsAcyclic)
    {base target : Set V} (hBase : (G.induce base).Connected) (hTarget : (G.induce target).Connected)
    (hSub : base ⊆ target) {radius : ℤ} (hRadius : 1 ≤ radius) (allocation : IntegerGraphFlow G base radius) :
    ∃ result : IntegerGraphFlow G target (4 ^ (target.ncard - base.ncard) * radius),
      ∀ v : base, result.label ⟨v.val, hSub v.property⟩ = allocation.label v := by
  classical
  have go (m : ℕ) : ∀ {base : Set V} (hBase : (G.induce base).Connected) (hSub : base ⊆ target)
      {radius : ℤ}, 1 ≤ radius → ∀ allocation : IntegerGraphFlow G base radius,
      target.ncard - base.ncard = m → ∃ result : IntegerGraphFlow G target (4 ^ m * radius),
        ∀ v : base, result.label ⟨v.val, hSub v.property⟩ = allocation.label v := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro base hBase hSub radius hRadius allocation hm
      by_cases he : base = target
      · subst base
        have hn : m = 0 := by simpa using hm.symm
        let result := allocation.enlarge (show radius ≤ 4 ^ m * radius by simp [hn])
        exact ⟨result, fun _ => rfl⟩
      · obtain ⟨x, hx, y, hy, hxy, hOnly, hConn⟩ := connected_step hAcyclic hBase hTarget hSub he
        let larger := insert x base
        have hLarger : larger ⊆ target := Set.insert_subset_iff.mpr ⟨hx.1, hSub⟩
        have hCount : target.ncard - larger.ncard + 1 = m := (remaining_after_insert hSub hx).trans hm
        let y' : base := ⟨y, hy⟩
        have hY : |allocation.label y'| ≤ radius := abs_le.mpr (allocation.flow.rows ⟨y', rfl⟩)
        obtain ⟨attached, hAttached⟩ := allocation.attach (by omega) hx.2 y' hxy hOnly hY
        let bigger := attached.enlarge (show radius + radius + 2 ≤ 4 * radius by omega)
        obtain ⟨built, hBuilt⟩ := ih (target.ncard - larger.ncard) (by omega : target.ncard - larger.ncard < m)
          hConn hLarger (by omega : 1 ≤ 4 * radius) bigger rfl
        have hExponent : 4 ^ (target.ncard - larger.ncard) * (4 * radius) = 4 ^ m * radius := by
          rw [← hCount, pow_succ, mul_assoc]
        let result := built.enlarge hExponent.le
        refine ⟨result, fun v => ?_⟩
        exact (hBuilt ⟨v.val, Set.mem_insert_of_mem _ v.property⟩).trans (hAttached v)
  exact go _ hBase hSub hRadius allocation rfl

/-- Place any number of leaves at earlier vertices with bounded labels, increasing the radius
linearly in the number of leaves. -/
theorem IntegerGraphFlow.extend_leaf_set [Finite V] {base target : Set V} (hSub : base ⊆ target)
    {radius P : ℤ} (hRadius : 0 ≤ radius) (hP : 0 ≤ P) (allocation : IntegerGraphFlow G base radius)
    (hParents : ∀ x ∈ target \ base, ∃ y : base, IsLeafAt G x y.val ∧ |allocation.label y| ≤ P) :
    ∃ result : IntegerGraphFlow G target (radius + (P + 2) * (target.ncard - base.ncard : ℕ)),
      ∀ v : base, result.label ⟨v.val, hSub v.property⟩ = allocation.label v := by
  classical
  have go (m : ℕ) : ∀ {base : Set V} (hSub : base ⊆ target) {radius : ℤ}, 0 ≤ radius →
      ∀ allocation : IntegerGraphFlow G base radius,
      (∀ x ∈ target \ base, ∃ y : base, IsLeafAt G x y.val ∧ |allocation.label y| ≤ P) →
      target.ncard - base.ncard = m → ∃ result : IntegerGraphFlow G target (radius + (P + 2) * m),
        ∀ v : base, result.label ⟨v.val, hSub v.property⟩ = allocation.label v := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro base hSub radius hRadius allocation hParents hm
      by_cases hEq : base = target
      · subst base
        have hm0 : m = 0 := by simpa using hm.symm
        let result := allocation.enlarge (show radius ≤ radius + (P + 2) * m by simp [hm0])
        exact ⟨result, fun _ => rfl⟩
      · have hDiff : (target \ base).Nonempty := by
          by_contra! h
          apply hEq
          exact Set.Subset.antisymm hSub fun w hw => by
            by_contra hn
            have : w ∈ target \ base := ⟨hw, hn⟩
            rwa [h] at this
        obtain ⟨x, hx⟩ := hDiff
        obtain ⟨y, hy, hY⟩ := hParents x hx
        let larger := insert x base
        have hLarger : larger ⊆ target := Set.insert_subset_iff.mpr ⟨hx.1, hSub⟩
        have hCount : target.ncard - larger.ncard + 1 = m := (remaining_after_insert hSub hx).trans hm
        obtain ⟨attached, hAttached⟩ := allocation.attach hRadius hx.2 y hy.1 (fun w _ hw => hy.2 w hw) hY
        have hNewParents (w) (hw : w ∈ target \ larger) :
            ∃ y : larger, IsLeafAt G w y.val ∧ |attached.label y| ≤ P := by
          have hBefore : w ∈ target \ base := ⟨hw.1, fun h => hw.2 (Set.mem_insert_of_mem _ h)⟩
          obtain ⟨z, hz, hZ⟩ := hParents w hBefore
          exact ⟨⟨z.val, Set.mem_insert_of_mem _ z.property⟩, hz, (hAttached z).symm ▸ hZ⟩
        obtain ⟨built, hBuilt⟩ := ih (target.ncard - larger.ncard) (by omega : target.ncard - larger.ncard < m)
          hLarger (by omega : 0 ≤ radius + P + 2) attached hNewParents rfl
        have hRad : radius + P + 2 + (P + 2) * (target.ncard - larger.ncard : ℕ) = radius + (P + 2) * m := by
          rw [← hCount, Nat.cast_add, Nat.cast_one]
          ring
        let result := built.enlarge hRad.le
        refine ⟨result, fun v => ?_⟩
        exact (hBuilt ⟨v.val, Set.mem_insert_of_mem _ v.property⟩).trans (hAttached v)
  exact go _ hSub hRadius allocation hParents rfl

end HarmoniousTrees
