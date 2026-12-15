module

public import HarmoniousTrees.TwoChainEntries
public import HarmoniousTrees.TwoChainGraphCertificate

@[expose] public section

/-! Complete a partially labelled rooted tree by the two signed forests and two groups. -/

namespace HarmoniousTrees.RootedOrientation

open RootedChains TwoRootedChains

variable {W : Type*} {H : SimpleGraph W} {p : W}

structure TwoChainGraph (O : RootedOrientation H p) where
  e : O.SignedForest
  f : O.SignedForest
  first : O.ChainGroup
  second : O.ChainGroup
  strict : e.order ≠ [] ∨ f.order ≠ [] ∨
    (first.first.order ≠ [] ∧ (first.second.map ChainTree.order).getD [] ≠ []) ∨
    (second.first.order ≠ [] ∧ (second.second.map ChainTree.order).getD [] ≠ [])

namespace TwoChainGraph

variable {O : RootedOrientation H p} (S : O.TwoChainGraph)

def plan : TwoChainPlan where
  eForest := S.e.plan
  fForest := S.f.plan
  firstGroup := S.first.plan
  secondGroup := S.second.plan
  strict := by
    rcases S.strict with h | h | ⟨hX, hY⟩ | ⟨hX, hY⟩
    · exact Or.inl fun hNil => h (List.length_eq_zero_iff.mp (S.e.shifts_length.symm.trans (congrArg List.length hNil)))
    · exact Or.inr (Or.inl fun hNil => h (List.length_eq_zero_iff.mp (S.f.shifts_length.symm.trans (congrArg List.length hNil))))
    · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))
      · exact fun h => hX (List.length_eq_zero_iff.mp (S.first.first.shifts_length.symm.trans (congrArg List.length h)))
      · cases hs : S.first.second with
        | none => exact False.elim (hY (by simp [hs]))
        | some b =>
          intro h
          have hb : b.shifts = [] := by simpa [ChainGroup.plan, hs] using h
          exact hY (by simpa [hs] using List.length_eq_zero_iff.mp (b.shifts_length.symm.trans (congrArg List.length hb)))
    · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))
      · exact fun h => hX (List.length_eq_zero_iff.mp (S.second.first.shifts_length.symm.trans (congrArg List.length h)))
      · cases hs : S.second.second with
        | none => exact False.elim (hY (by simp [hs]))
        | some b =>
          intro h
          have hb : b.shifts = [] := by simpa [ChainGroup.plan, hs] using h
          exact hY (by simpa [hs] using List.length_eq_zero_iff.mp (b.shifts_length.symm.trans (congrArg List.length hb)))

def order : List {x : W // x ≠ p} :=
  S.first.roots ++ (S.second.roots ++ (S.e.order ++ (S.first.proper ++ (S.f.order ++ S.second.proper))))

def entries : List ({x : W // x ≠ p} × ForkForm) :=
  S.first.rootEntries true S.plan.firstForm ++ (S.second.rootEntries false S.plan.secondForm ++
    (S.e.entries true S.plan.scale ++ (S.first.properEntries true S.plan.firstForm ++
      (S.f.entries false S.plan.scale ++ S.second.properEntries false S.plan.secondForm))))

@[simp] theorem entries_keys : S.entries.map Prod.fst = S.order := by
  simp [entries, order]

theorem values_perm (value : W → ForkForm) (hEntry : ∀ r ∈ S.entries, value r.1.val = r.2) :
    (S.order.map (value ∘ Subtype.val)).Perm S.plan.forms := by
  have hR₁ := S.first.root_values true S.plan.firstForm value fun r hr => by
    apply hEntry r
    simp [entries, hr]
  have hR₂ := S.second.root_values false S.plan.secondForm value fun r hr => by
    apply hEntry r
    simp [entries, hr]
  have hE := S.e.values true S.plan.scale value fun r hr => by
    apply hEntry r
    simp [entries, hr]
  have hG₁ := S.first.proper_values true S.plan.firstForm value fun r hr => by
    apply hEntry r
    simp [entries, hr]
  have hF := S.f.values false S.plan.scale value fun r hr => by
    apply hEntry r
    simp [entries, hr]
  have hG₂ := S.second.proper_values false S.plan.secondForm value fun r hr => by
    apply hEntry r
    simp [entries, hr]
  simp only [order, List.map_append, hR₁, hR₂, hE, hF, hG₁, hG₂, TwoChainPlan.forms, GroupPlan.rows]
  simpa only [List.append_assoc, plan] using interleave_group_roots
    ((S.plan.firstGroup.roots true).map S.plan.firstForm) ((S.plan.secondGroup.roots false).map S.plan.secondForm)
    (S.e.plan.rows.map (forestForm true S.plan.scale)) (S.f.plan.rows.map (forestForm false S.plan.scale))
    ((S.plan.firstGroup.chainRows true).map S.plan.firstForm)
    ((S.plan.secondGroup.chainRows false).map S.plan.secondForm)

theorem edge_values (value : W → ForkForm) (hEntry : ∀ r ∈ S.entries, value r.1.val = r.2)
    (hESeeds : S.e.seeds.map value = (forestParents S.e.multiples).map (forestForm true S.plan.scale))
    (hFSeeds : S.f.seeds.map value = (forestParents S.f.multiples).map (forestForm false S.plan.scale))
    (hR₁ : S.first.roots.map (value ∘ O.parent) = (S.first.plan.rootShifts true).map (axisForm S.plan.scale))
    (hR₂ : S.second.roots.map (value ∘ O.parent) = (S.second.plan.rootShifts false).map (axisForm S.plan.scale)) :
    S.order.map (fun w => forkAdd (value w.val) (value (O.parent w))) = S.plan.colours := by
  have hE := S.e.edge_values true S.plan.scale value hESeeds fun r hr => by
    apply hEntry r
    simp [entries, hr]
  have hF := S.f.edge_values false S.plan.scale value hFSeeds fun r hr => by
    apply hEntry r
    simp [entries, hr]
  have h₁ := S.first.root_edge_values true S.plan.scale S.plan.firstForm value (fun r hr => by
    apply hEntry r
    simp [entries, hr]) hR₁
  have h₂ := S.second.root_edge_values false S.plan.scale S.plan.secondForm value (fun r hr => by
    apply hEntry r
    simp [entries, hr]) hR₂
  have hG₁ := S.first.proper_edge_values true S.plan.firstForm S.plan.first_form_add value (fun r hr => by
    apply hEntry r
    simp [entries, hr]) (fun r hr => by
    apply hEntry r
    simp [entries, hr])
  have hG₂ := S.second.proper_edge_values false S.plan.secondForm S.plan.second_form_add value (fun r hr => by
    apply hEntry r
    simp [entries, hr]) (fun r hr => by
    apply hEntry r
    simp [entries, hr])
  simp only [order, List.map_append, hE, hF, h₁, h₂, hG₁, hG₂, S.plan.colours_by_block]
  rfl

end TwoChainGraph

end HarmoniousTrees.RootedOrientation

namespace HarmoniousTrees

open RootedOrientation RootedChains TwoRootedChains

private theorem axisForm_add (scale a b : ℤ) :
    axisForm scale (a + b) = forkAdd (axisForm scale a) (axisForm scale b) := by
  simp [axisForm, forkAdd, mul_add]

/-- Complete a partially assigned graph when the two forests and two groups have been
partitioned and the prescribed signs at their boundary parents hold. -/
theorem rootedInteger_of_graph_two_chains {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf)) (S : O.TwoChainGraph)
    (old : List {x : {x : V // x ≠ g} // x ≠ belowLeafRoot hLeaf})
    (initial : {x : V // x ≠ g} → ℤ)
    (hCover : ∀ w, w ∈ old ++ S.order) (hUnique : (old ++ S.order).Nodup)
    (hOldNoDup : (initial (belowLeafRoot hLeaf) :: old.map (initial ∘ Subtype.val)).Nodup)
    (hOldColours : (initial (belowLeafRoot hLeaf) :: old.map (fun w => initial w.val + initial (O.parent w))).Perm
      (initial (belowLeafRoot hLeaf) :: old.map (initial ∘ Subtype.val)))
    (hOldParents : ∀ w ∈ old ++ S.first.roots ++ S.second.roots,
      O.parent w = belowLeafRoot hLeaf ∨ ∃ q ∈ old, q.val = O.parent w)
    (hFixedSeeds : ∀ w ∈ S.e.seeds ++ S.f.seeds,
      w = belowLeafRoot hLeaf ∨ ∃ q ∈ old, q.val = w)
    (hE : S.e.seeds.map initial = S.e.multiples.map (fun m : ℕ => -(m : ℤ)))
    (hF : S.f.seeds.map initial = S.f.multiples.map (fun m : ℕ => (m : ℤ)))
    (hFirst : S.first.roots.map (initial ∘ O.parent) = S.first.plan.rootShifts true)
    (hSecond : S.second.roots.map (initial ∘ O.parent) = S.second.plan.rootShifts false) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label ∧
      ∀ w : {x : V // x ≠ g}, (w = belowLeafRoot hLeaf ∨ ∃ q ∈ old, q.val = w) →
        initial w = 0 → label w.val = 0 := by
  classical
  let r := belowLeafRoot hLeaf
  let ax := axisForm S.plan.scale
  let newRows := S.entries.map (fun w => (w.1.val, w.2))
  let data := (r, ax (initial r)) :: (old.map (fun w => (w.val, ax (initial w.val))) ++ newRows)
  let value (w : {x : V // x ≠ g}) := (data.lookup w).getD (ax 0)
  have hDataKeys : data.map Prod.fst = r :: (old ++ S.order).map Subtype.val := by
    have hNewKeys : newRows.map Prod.fst = S.order.map Subtype.val := by
      rw [← S.entries_keys]
      simp only [newRows, List.map_map]
      rfl
    simp [data, hNewKeys, Function.comp_def]
  have hDataNo : (data.map Prod.fst).Nodup := by
    rw [hDataKeys]
    refine List.nodup_cons.mpr ⟨?_, hUnique.map Subtype.val_injective⟩
    intro h
    obtain ⟨w, _, hw⟩ := List.mem_map.mp h
    exact w.property hw
  have hData {w : {x : V // x ≠ g}} {x : ForkForm} (h : (w, x) ∈ data) : value w = x := by
    change (data.lookup w).getD (ax 0) = x
    rw [lookup_row_of_mem _ hDataNo h]
    rfl
  have hAtRoot : value r = ax (initial r) := hData (by simp [data])
  have hOnOld (w) (hw : w ∈ old) : value w.val = ax (initial w.val) := hData (by
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hw)))
  have hSetup (w) (hw : w = r ∨ ∃ q ∈ old, q.val = w) : value w = ax (initial w) := by
    rcases hw with rfl | ⟨q, hq, rfl⟩
    · exact hAtRoot
    · exact hOnOld q hq
  have hKnownParent (w) (hw : w ∈ old ++ S.first.roots ++ S.second.roots) :
      value (O.parent w) = ax (initial (O.parent w)) := hSetup _ (hOldParents w hw)
  have hNew (w : _ × ForkForm) (hw : w ∈ S.entries) : value w.1.val = w.2 := hData (by
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hw)))
  have hOldLabelValues : (value r :: old.map (fun w => value w.val)) =
      (initial r :: old.map (initial ∘ Subtype.val)).map ax := by
    simp only [hAtRoot, List.map_cons, List.map_map, Function.comp_def]
    exact congrArg (_ :: ·) (List.map_congr_left hOnOld)
  have hOldNumericColours : (value r :: old.map (fun w => forkAdd (value w.val) (value (O.parent w)))).Perm
      (value r :: old.map (fun w => value w.val)) := by
    have he : old.map (fun w => forkAdd (value w.val) (value (O.parent w))) =
        old.map (fun w => ax (initial w.val + initial (O.parent w))) := by
      apply List.map_congr_left
      intro w hw
      rw [hOnOld w hw, hKnownParent w (by simp [hw])]
      exact (axisForm_add _ _ _).symm
    rw [he, hAtRoot]
    have hRest : old.map (fun w => value w.val) = old.map (fun w => ax (initial w.val)) :=
      List.map_congr_left hOnOld
    rw [hRest]
    simpa only [r, List.map_cons, List.map_map, Function.comp_def] using hOldColours.map ax
  have hESeeds : S.e.seeds.map value = (forestParents S.e.multiples).map (forestForm true S.plan.scale) := by
    have hMap : S.e.seeds.map value = S.e.seeds.map (ax ∘ initial) :=
      List.map_congr_left (fun w hw => hSetup _ (hFixedSeeds _ (List.mem_append_left _ hw)))
    rw [hMap, ← List.map_map, hE]
    simp [ax, forestParents, forestForm, axisForm, List.map_map, Function.comp_def]
  have hFSeeds : S.f.seeds.map value = (forestParents S.f.multiples).map (forestForm false S.plan.scale) := by
    have hMap : S.f.seeds.map value = S.f.seeds.map (ax ∘ initial) :=
      List.map_congr_left (fun w hw => hSetup _ (hFixedSeeds _ (List.mem_append_right _ hw)))
    rw [hMap, ← List.map_map, hF]
    simp [ax, forestParents, forestForm, axisForm, List.map_map, Function.comp_def]
  have hR₁ : S.first.roots.map (value ∘ O.parent) = (S.first.plan.rootShifts true).map ax := by
    have hMap : S.first.roots.map (value ∘ O.parent) = S.first.roots.map (ax ∘ initial ∘ O.parent) :=
      List.map_congr_left (fun w hw => hKnownParent w (by simp [hw]))
    rw [hMap, ← List.map_map, hFirst]
  have hR₂ : S.second.roots.map (value ∘ O.parent) = (S.second.plan.rootShifts false).map ax := by
    have hMap : S.second.roots.map (value ∘ O.parent) = S.second.roots.map (ax ∘ initial ∘ O.parent) :=
      List.map_congr_left (fun w hw => hKnownParent w (by simp [hw]))
    rw [hMap, ← List.map_map, hSecond]
  have hNewLabels : (S.order.map (fun w => value w.val)).Perm S.plan.forms := S.values_perm value hNew
  have hNewColours := S.edge_values value hNew hESeeds hFSeeds hR₁ hR₂
  obtain ⟨label, hLabel, hZero⟩ := rootedInteger_of_two_chain_forms hG hLeaf O S.plan _ hOldNoDup
    value old S.order hCover hOldLabelValues hOldNumericColours hNewLabels (List.Perm.of_eq hNewColours)
  exact ⟨label, hLabel, fun w hw hwZero => hZero w (initial w) (hSetup w hw) hwZero⟩

end HarmoniousTrees
