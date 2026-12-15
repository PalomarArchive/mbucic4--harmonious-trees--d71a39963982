module

public import HarmoniousTrees.BoundedSkeletonRouting
public import HarmoniousTrees.IntegerRoutingGraph

@[expose] public section

/-!
Transport the bounded skeleton labels and the routing sets to a relabelled graph.
-/

namespace HarmoniousTrees.BoundedSkeletonResidues

variable {W : Type*} {n : ℕ}

theorem rows_eq_range (e : W ≃ Vertex n) :
    (rows n : Set ℤ) = Set.range (Vertex.label n ∘ e) := by
  ext z
  rw [Finset.mem_coe, mem_rows, Set.mem_range]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨e.symm w, by simp⟩
  · rintro ⟨w, rfl⟩
    exact ⟨e w, rfl⟩

theorem columns_eq_edge_range (G : SimpleGraph W) (e : W ≃ Vertex n) :
    (columns (G.map e) : Set ℤ) = Set.range (fun edge : G.edgeSet =>
      HarmoniousTrees.edgeSum (Vertex.label n ∘ e) edge.val) := by
  ext z
  rw [Finset.mem_coe, mem_columns, Set.mem_range]
  constructor
  · rintro ⟨x, y, hAdj, he⟩
    have hOldAdj : G.Adj (e.symm x) (e.symm y) :=
      (SimpleGraph.Iso.map e G).symm.map_adj_iff.mpr hAdj
    refine ⟨⟨s(e.symm x, e.symm y), hOldAdj⟩, ?_⟩
    simpa only [HarmoniousTrees.edgeSum_mk, Function.comp_def, Equiv.apply_symm_apply] using he
  · rintro ⟨⟨edge, hEdge⟩, he⟩
    change HarmoniousTrees.edgeSum (Vertex.label n ∘ e) edge = z at he
    revert hEdge he
    refine edge.inductionOn ?_
    intro x y hAdj hSum
    exact ⟨e x, e y, (SimpleGraph.Iso.map e G).map_adj_iff.mpr hAdj, hSum⟩

theorem coded_distinct_edge_sums (G : SimpleGraph W) (e : W ≃ Vertex n) :
    HarmoniousTrees.HasDistinctEdgeSums G (Vertex.label n ∘ e) := by
  apply (HarmoniousTrees.hasDistinctEdgeSums_iff G _).mpr
  intro x y u v hxy huv h
  let E₁ : (G.map e).edgeSet := ⟨s(e x, e y), (SimpleGraph.Iso.map e G).map_adj_iff.mpr hxy⟩
  let E₂ : (G.map e).edgeSet := ⟨s(e u, e v), (SimpleGraph.Iso.map e G).map_adj_iff.mpr huv⟩
  have he : E₁ = E₂ := edgeColour_injective _ h
  have hm := congrArg (fun a : (G.map e).edgeSet => Sym2.map e.symm a.val) he
  simpa only [E₁, E₂, Sym2.map_mk, Equiv.symm_apply_apply] using hm

theorem starts_eq_coded_diff (G : SimpleGraph W) (e : W ≃ Vertex n) :
    (starts (G.map e) : Set ℤ) =
      (Set.range fun edge : G.edgeSet => HarmoniousTrees.edgeSum (Vertex.label n ∘ e) edge.val) \
        Set.range (Vertex.label n ∘ e) := by
  rw [starts, Finset.coe_sdiff, rows_eq_range e, columns_eq_edge_range G e]

theorem targets_eq_coded_diff (G : SimpleGraph W) (e : W ≃ Vertex n) :
    (targets (G.map e) : Set ℤ) =
      (Set.range (Vertex.label n ∘ e) \
        (Set.range fun edge : G.edgeSet => HarmoniousTrees.edgeSum (Vertex.label n ∘ e) edge.val)) \
        {gap (G.map e)} := by
  rw [targets, Finset.coe_erase, Finset.coe_sdiff, rows_eq_range e, columns_eq_edge_range G e]

theorem occupied_eq_coded (G : SimpleGraph W) (e : W ≃ Vertex n) :
    (occupied (G.map e) : Set ℤ) =
      Set.range (Vertex.label n ∘ e) ∪
        (Set.range fun edge : G.edgeSet => HarmoniousTrees.edgeSum (Vertex.label n ∘ e) edge.val) := by
  rw [occupied, Finset.coe_union, rows_eq_range e, columns_eq_edge_range G e]

theorem gap_in_coded_diff (G : SimpleGraph W) (e : W ≃ Vertex n) :
    gap (G.map e) ∈ Set.range (Vertex.label n ∘ e) \
      (Set.range fun edge : G.edgeSet => HarmoniousTrees.edgeSum (Vertex.label n ∘ e) edge.val) := by
  rw [← rows_eq_range e, ← columns_eq_edge_range G e, ← Finset.coe_sdiff, Finset.mem_coe]
  exact gap_mem _

theorem routing_of_equiv {G : SimpleGraph W} (hTree : G.IsTree) (e : W ≃ Vertex n) :
    Nonempty (IntegerRayRouting.Routing (modA n) (modB n) (starts (G.map e)) (targets (G.map e)) 0
      (8 * modA n + modA n * modB n) (occupied (G.map e))) :=
  routing_of_tree ((SimpleGraph.Iso.map e G).isTree_iff.mp hTree)

theorem card_vertex (n : ℕ) : Nat.card (Vertex n) = n + 3 := by
  rw [Nat.card_eq_fintype_card]
  change ((Finset.univ : Finset (Fin 3 ⊕ Fin n)).map _).card = n + 3
  rw [Finset.card_map, Finset.card_univ]
  simp [Nat.add_comm]

/-- A finite skeleton can be coded so its three distinguished vertices
occupy their named positions. -/
theorem exists_vertex_coding [Finite W] (g u v : W)
    (hgu : g ≠ u) (hgv : g ≠ v) (huv : u ≠ v) (hCard : Nat.card W = n + 3) :
    ∃ e : W ≃ Vertex n, e g = .hub ∧ e u = .u ∧ e v = .v := by
  classical
  let : Fintype W := Fintype.ofFinite _
  have hCard' : Fintype.card W = Fintype.card (Vertex n) := by
    simpa only [Nat.card_eq_fintype_card] using hCard.trans (card_vertex n).symm
  let e := Fintype.equivOfCardEq hCard'
  let choice : Fin 3 → W := Fin.cases g (Fin.cases u (fun _ => v))
  let marked : Fin 3 → Vertex n := Fin.cases .hub (Fin.cases .u (fun _ => .v))
  have hChoice : Function.Injective choice := by
    intro i j he
    fin_cases i <;> fin_cases j <;>
      first | rfl | (exfalso; exact hgu he) | (exfalso; exact hgv he) |
        (exfalso; exact huv he) | (exfalso; exact hgu he.symm) |
        (exfalso; exact hgv he.symm) | (exfalso; exact huv he.symm)
  have hMarked : Function.Injective marked := by
    intro i j he
    fin_cases i <;> fin_cases j <;> first | rfl | cases he
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (e ∘ choice) marked
    (e.injective.comp hChoice) hMarked
  exact ⟨e.trans σ, hσ 0, hσ 1, hσ 2⟩

/-- Realize the skeleton routes on actual leaves of the two auxiliary hubs. -/
theorem exists_routed_labels_of_equiv {V : Type*} [Finite V] (G : SimpleGraph V)
    (core : Set V) (hTree : (G.induce core).IsTree) (e : core ≃ Vertex n) (u v : core)
    (hu : e u = .u) (hv : e v = .v) (leavesU leavesV : Finset V)
    (hU : ∀ w ∈ leavesU, IsLeafAt G w u.val ∧ w ∉ core)
    (hV : ∀ w ∈ leavesV, IsLeafAt G w v.val ∧ w ∉ core)
    (hCountU : (8 * modA n + modA n * modB n + 1).toNat ≤ leavesU.card)
    (hCountV : (8 * modA n + modA n * modB n + 1).toNat ≤ leavesV.card) :
    let H := (G.induce core).map e
    let old := Vertex.label n ∘ e
    ∃ R : IntegerRayRouting.Routing (modA n) (modB n) (starts H) (targets H) 0
      (8 * modA n + modA n * modB n) (occupied H),
      ∃ chosen : Fin R.arrows.length ↪ V, (∀ i, chosen i ∈ leavesU ∨ chosen i ∈ leavesV) ∧
        Nonempty (IntegerRayRouting.RoutedLabels G core old (gap H) R chosen) := by
  have hPosA : 0 < modA n := lt_trans (by decide) (modA_gt_one n)
  have hPosB := modB_pos n
  have hNe : u.val ≠ v.val := by
    intro he
    have he' : e u = e v := congrArg e (Subtype.ext he)
    rw [hu, hv] at he'
    cases he'
  obtain ⟨R⟩ := routing_of_equiv hTree e
  have hUValue : (Vertex.label n ∘ e) u = -modA n := congrArg (Vertex.label n) hu
  have hVValue : (Vertex.label n ∘ e) v = modB n := congrArg (Vertex.label n) hv
  refine ⟨R, IntegerRayRouting.exists_routed_labels R hPosA hPosB core u v hNe
    (Vertex.label n ∘ e) _ hUValue hVValue ((labels_injective n).comp e.injective)
    (coded_distinct_edge_sums _ e) (starts_eq_coded_diff _ e) (targets_eq_coded_diff _ e)
    (gap_in_coded_diff _ e) ?_ leavesU leavesV hU hV ?_ ?_⟩
  · rw [← occupied_eq_coded (G.induce core) e]
  · simpa only [sub_zero] using hCountU
  · simpa only [sub_zero] using hCountV

end HarmoniousTrees.BoundedSkeletonResidues
