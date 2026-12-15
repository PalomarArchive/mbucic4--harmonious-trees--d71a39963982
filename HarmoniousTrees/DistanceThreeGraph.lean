module

public import HarmoniousTrees.DistanceThreePartition
public import HarmoniousTrees.TwoChainGraph

@[expose] public section

/-!
Repeat zero at distance three using two single-tree groups and signed forests.
The other children of the repeated zero receive fixed negative labels.
-/

namespace HarmoniousTrees.RootedOrientation.DistanceThreeChart

open RootedChains TwoRootedChains

variable {W : Type*} [Finite W] {H : SimpleGraph W} {p : W} {O : RootedOrientation H p}

noncomputable def magnitudes (C : O.DistanceThreeChart) : List ℕ :=
  List.ofFn (fun i : Fin C.extras.length => i.val + 2)

theorem magnitudes_pos (C : O.DistanceThreeChart) {m : ℕ} (h : m ∈ C.magnitudes) : 0 < m := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
  omega

noncomputable def graph (C : O.DistanceThreeChart) : O.TwoChainGraph where
  e := ⟨C.boundary .e, C.order .e, (C.indexed .e).boundaryOrdered, 1 :: C.magnitudes,
    by simp [boundary, magnitudes], by
      intro m hm
      rcases List.mem_cons.mp hm with rfl | h
      · decide
      · exact C.magnitudes_pos h⟩
  f := ⟨C.boundary .f, C.order .f, (C.indexed .f).boundaryOrdered, [1], rfl, by simp⟩
  first := ⟨⟨C.first, C.order .first, (C.indexed .first).ordered (seeds := [C.first])⟩,
    none, by simpa using C.first_nonempty⟩
  second := ⟨⟨C.second, C.order .second, (C.indexed .second).ordered (seeds := [C.second])⟩,
    none, by simpa using C.second_nonempty⟩
  strict := Or.inl C.e_nonempty

theorem graph_vertices (C : O.DistanceThreeChart) : C.old ++ C.graph.order = C.vertices := by
  simp only [graph, TwoChainGraph.order, ChainGroup.roots, ChainGroup.proper, Option.toList_none,
    Option.map_none, Option.getD_none, List.append_nil, List.map_nil, vertices, blocks,
    List.flatten_cons, List.flatten_nil, List.map_cons, List.cons_append, List.nil_append,
    List.append_assoc]

noncomputable def extraValues (C : O.DistanceThreeChart) : List ℤ :=
  C.magnitudes.map (fun m : ℕ => -(m : ℤ))

noncomputable def extraTable (C : O.DistanceThreeChart) : List (W × ℤ) :=
  (C.extras.map Subtype.val).zip C.extraValues

theorem extraTable_keys (C : O.DistanceThreeChart) : C.extraTable.map Prod.fst = C.extras.map Subtype.val :=
  List.map_fst_zip (by simp [extraValues, magnitudes])

theorem extraTable_values (C : O.DistanceThreeChart) : C.extraTable.map Prod.snd = C.extraValues :=
  List.map_snd_zip (by simp [extraValues, magnitudes])

noncomputable def initialTable (C : O.DistanceThreeChart) : List (W × ℤ) :=
  [(p, -1), (C.u.val.val, 1), (C.x.val, 0)] ++ C.extraTable

theorem initialTable_keys_nodup (C : O.DistanceThreeChart) :
    (C.initialTable.map Prod.fst).Nodup := by
  have h : C.initialTable.map Prod.fst = p :: C.old.map Subtype.val := by
    simp only [initialTable, List.map_cons, extraTable_keys, old,
      List.cons_append, List.nil_append]
  rw [h]
  refine List.nodup_cons.mpr ⟨?_, C.old_nodup.map Subtype.val_injective⟩
  intro h
  obtain ⟨v, _, hv⟩ := List.mem_map.mp h
  exact v.property hv

noncomputable def initial (C : O.DistanceThreeChart) (w : W) : ℤ := by
  classical
  exact rowLabel C.initialTable w

theorem initial_root (C : O.DistanceThreeChart) : C.initial p = -1 := by
  classical
  exact rowLabel_of_mem C.initialTable_keys_nodup (by simp [initialTable])

theorem initial_u (C : O.DistanceThreeChart) : C.initial C.u.val.val = 1 := by
  classical
  exact rowLabel_of_mem C.initialTable_keys_nodup (by simp [initialTable])

theorem initial_x (C : O.DistanceThreeChart) : C.initial C.x.val = 0 := by
  classical
  exact rowLabel_of_mem C.initialTable_keys_nodup (by simp [initialTable])

theorem initial_extras (C : O.DistanceThreeChart) :
    C.extras.map (C.initial ∘ Subtype.val) = C.extraValues := by
  classical
  have h := rowLabel_map_of_rows C.initialTable_keys_nodup (localRows := C.extraTable)
    (fun _ hw => List.mem_append_right _ hw)
  rw [C.extraTable_keys, List.map_map, C.extraTable_values] at h
  exact h

theorem initial_values_nodup (C : O.DistanceThreeChart) :
    (C.initial p :: C.old.map (C.initial ∘ Subtype.val)).Nodup := by
  have hExtraNd : C.extraValues.Nodup := by
    rw [extraValues, magnitudes, List.map_ofFn, List.nodup_ofFn]
    intro i j h
    change -((i.val + 2 : ℕ) : ℤ) = -((j.val + 2 : ℕ) : ℤ) at h
    have he : i.val + 2 = j.val + 2 := by exact_mod_cast (neg_inj.mp h)
    exact Fin.ext (Nat.add_right_cancel he)
  have hLt (v : ℤ) (hv : v ∈ C.extraValues) : v < -1 := by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
    omega
  change (C.initial p :: C.initial C.u.val.val :: C.initial C.x.val ::
    C.extras.map (C.initial ∘ Subtype.val)).Nodup
  rw [C.initial_root, C.initial_u, C.initial_x, C.initial_extras]
  simp only [List.nodup_cons, hExtraNd, and_true, List.mem_cons, not_or]
  refine ⟨⟨by decide, by decide, ?_⟩, ⟨⟨by decide, ?_⟩, ?_⟩⟩ <;>
    intro h <;> have hh := hLt _ h <;> omega

theorem initial_colours_perm (C : O.DistanceThreeChart) :
    (C.initial p :: C.old.map (fun w => C.initial w.val + C.initial (O.parent w))).Perm
      (C.initial p :: C.old.map (C.initial ∘ Subtype.val)) := by
  have hExtra : C.extras.map (fun w => C.initial w.val + C.initial (O.parent w)) =
      C.extras.map (C.initial ∘ Subtype.val) := by
    apply List.map_congr_left
    intro w hw
    rw [((C.extras_mem w).mp hw).1, C.initial_x, add_zero]
    rfl
  simp only [old, List.map_cons, Function.comp_apply, C.initial_root, C.initial_u, C.initial_x,
    C.u.property, C.xChild, hExtra]
  exact (List.Perm.swap 1 0 _).cons (-1)

theorem known_parents (C : O.DistanceThreeChart) (w : {x : W // x ≠ p})
    (hw : w ∈ C.old ++ C.graph.first.roots ++ C.graph.second.roots) :
    O.parent w = p ∨ ∃ q ∈ C.old, q.val = O.parent w := by
  have hx : C.x ∈ C.old := (C.old_mem C.x).mpr (Or.inr (Or.inl rfl))
  have hu : C.u.val ∈ C.old := (C.old_mem C.u.val).mpr (Or.inl rfl)
  simp only [graph, ChainGroup.roots, Option.toList_none, List.map_nil, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, C.old_mem, Fixed] at hw
  rcases hw with ((rfl | rfl | he) | rfl) | rfl
  · exact Or.inl C.u.property
  · exact Or.inr ⟨C.u.val, hu, C.xChild.symm⟩
  · exact Or.inr ⟨C.x, hx, he.1.symm⟩
  · exact Or.inr ⟨C.x, hx, C.firstChild.symm⟩
  · exact Or.inr ⟨C.x, hx, C.secondChild.symm⟩

theorem seeds_known (C : O.DistanceThreeChart) (w : W) (hw : w ∈ C.graph.e.seeds ++ C.graph.f.seeds) :
    w = p ∨ ∃ q ∈ C.old, q.val = w := by
  simp only [graph, boundary, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with (h | h) | h
  · exact Or.inl h
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    exact Or.inr ⟨v, (C.old_mem v).mpr (Or.inr (Or.inr ((C.extras_mem v).mp hv))), rfl⟩
  · exact Or.inr ⟨C.u.val, (C.old_mem C.u.val).mpr (Or.inl rfl), h.symm⟩

theorem e_initial (C : O.DistanceThreeChart) :
    C.graph.e.seeds.map C.initial = C.graph.e.multiples.map (fun m : ℕ => -(m : ℤ)) := by
  simp only [graph, boundary, List.map_cons, C.initial_root, List.map_map, C.initial_extras, extraValues]
  rfl

theorem f_initial (C : O.DistanceThreeChart) :
    C.graph.f.seeds.map C.initial = C.graph.f.multiples.map (fun m : ℕ => (m : ℤ)) := by
  simp only [graph, boundary, List.map_cons, List.map_nil, C.initial_u]
  rfl

theorem first_initial (C : O.DistanceThreeChart) :
    C.graph.first.roots.map (C.initial ∘ O.parent) = C.graph.first.plan.rootShifts true := by
  simp only [graph, ChainGroup.roots, ChainGroup.plan, GroupPlan.rootShifts, Option.isSome_none,
    Bool.false_eq_true, ite_false, Option.toList_none, List.map_nil, List.map_cons,
    Function.comp_apply, C.firstChild, C.initial_x]

theorem second_initial (C : O.DistanceThreeChart) :
    C.graph.second.roots.map (C.initial ∘ O.parent) = C.graph.second.plan.rootShifts false := by
  simp only [graph, ChainGroup.roots, ChainGroup.plan, GroupPlan.rootShifts, Option.isSome_none,
    Bool.false_eq_true, ite_false, Option.toList_none, List.map_nil, List.map_cons,
    Function.comp_apply, C.secondChild, C.initial_x]

end HarmoniousTrees.RootedOrientation.DistanceThreeChart

namespace HarmoniousTrees

open RootedOrientation

theorem rootedInteger_of_distance_three_chart {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf)) (C : O.DistanceThreeChart) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label ∧ label C.x.val.val = 0 := by
  obtain ⟨label, hLabel, hZeros⟩ := rootedInteger_of_graph_two_chains hG hLeaf O C.graph C.old C.initial
    (fun w => C.graph_vertices.symm ▸ C.vertices_mem w) (C.graph_vertices.symm ▸ C.vertices_nodup)
    C.initial_values_nodup C.initial_colours_perm C.known_parents C.seeds_known
    C.e_initial C.f_initial C.first_initial C.second_initial
  have hx : C.x ∈ C.old := (C.old_mem C.x).mpr (Or.inr (Or.inl rfl))
  exact ⟨label, hLabel, hZeros C.x.val (Or.inr ⟨C.x, hx, rfl⟩) C.initial_x⟩

theorem rootedInteger_of_fork_at_distance_three {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf)) (u v : O.Branch) (hNe : u ≠ v)
    (x : {w : {w : V // w ≠ g} // w ≠ belowLeafRoot hLeaf}) (hx : O.parent x = u.val.val)
    (hFork : O.Fork x.val) : ∃ label : V → ℤ, IsRootedIntegerLabelling G g label := by
  obtain ⟨C⟩ := DistanceThreeChart.exists_chart u v hNe x hx hFork
  obtain ⟨label, hLabel, _⟩ := rootedInteger_of_distance_three_chart hG hLeaf O C
  exact ⟨label, hLabel⟩

end HarmoniousTrees
