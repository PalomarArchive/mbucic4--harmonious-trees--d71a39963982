module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

@[expose] public section

/-! The contraction of groups of size at most two in an acyclic graph.
Each edge keeps its original identity, so parallel edges are counted. -/

namespace HarmoniousTrees.RankedForest

open scoped BigOperators

variable {V W : Type*} {G : SimpleGraph V}

noncomputable def leftGroup (group : V → W) (e : G.edgeSet) : W :=
  group e.val.out.1

noncomputable def rightGroup (group : V → W) (e : G.edgeSet) : W :=
  group e.val.out.2

private theorem adj_out (e : G.edgeSet) : G.Adj e.val.out.1 e.val.out.2 := by
  change s(e.val.out.1, e.val.out.2) ∈ G.edgeSet
  simpa only [Sym2.mk_fst_out_snd_out] using e.property

theorem left_ne_right {group : V → W}
    (hIndependent : ∀ ⦃v w⦄, G.Adj v w → group v ≠ group w) (e : G.edgeSet) :
    leftGroup group e ≠ rightGroup group e :=
  hIndependent (adj_out e)

private theorem card_vertices_over_le [Finite V] (group : V → W)
    (hFiber : ∀ w : W, Nat.card {v // group v = w} ≤ 2) (groups : Finset W) :
    Nat.card {v : V // group v ∈ groups} ≤ 2 * groups.card := by
  classical
  let (w : groups) : Fintype {v // group v = w.val} := Fintype.ofFinite _
  let pack (v : {v : V // group v ∈ groups}) :
      Σ w : groups, {u // group u = w.val} :=
    ⟨⟨group v.val, v.property⟩, ⟨v.val, rfl⟩⟩
  have hPack : Function.Injective pack := by
    intro v u h
    exact Subtype.ext (congrArg (fun z => z.2.val) h)
  calc
    _ ≤ Nat.card (Σ w : groups, {u // group u = w.val}) :=
      Nat.card_le_card_of_injective pack hPack
    _ = ∑ w : groups, Fintype.card {u // group u = w.val} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    _ ≤ ∑ _w : groups, 2 := Finset.sum_le_sum fun w _ => by
      rw [← Nat.card_eq_fintype_card]
      exact hFiber w.val
    _ = 2 * groups.card := by simp [Nat.mul_comm]

theorem card_groupEdges_lt [Finite V] (hG : G.IsAcyclic) (group : V → W)
    (hFiber : ∀ w : W, Nat.card {v // group v = w} ≤ 2) (groups : Finset W)
    (hGroups : groups.Nonempty) :
    Nat.card {e : G.edgeSet // leftGroup group e ∈ groups ∧ rightGroup group e ∈ groups} <
      2 * groups.card := by
  classical
  let vertices : Set V := {v | group v ∈ groups}
  let selected := {e : G.edgeSet // leftGroup group e ∈ groups ∧ rightGroup group e ∈ groups}
  change Nat.card selected < 2 * groups.card
  have hVert : Nat.card vertices ≤ 2 * groups.card :=
    card_vertices_over_le group hFiber groups
  by_cases hSelected : Nonempty selected
  · let first := Classical.choice hSelected
    let : Nonempty vertices := ⟨⟨first.val.val.out.1, first.property.1⟩⟩
    let into (e : selected) : (G.induce vertices).edgeSet :=
      ⟨s((⟨e.val.val.out.1, e.property.1⟩ : vertices), ⟨e.val.val.out.2, e.property.2⟩),
        adj_out e.val⟩
    have hInto : Function.Injective into := by
      intro e f h
      apply Subtype.ext
      apply Subtype.ext
      have hOriginal := congrArg
        (fun a : (G.induce vertices).edgeSet => a.val.map Subtype.val) h
      simpa only [into, Sym2.map_mk, Sym2.mk_fst_out_snd_out] using hOriginal
    have hEdge := Nat.card_le_card_of_injective into hInto
    have hForest := (hG.induce vertices).ncard_edgeSet_add_one_le_card
    change Nat.card (G.induce vertices).edgeSet + 1 ≤ Nat.card vertices at hForest
    omega
  · let : IsEmpty selected := not_nonempty_iff.mp hSelected
    simpa only [Nat.card_of_isEmpty] using Nat.mul_pos (by decide : 0 < 2) hGroups.card_pos

noncomputable def groupEdges [Finite V] (G : SimpleGraph V) (group : V → W) (groups : Finset W) :
    Finset G.edgeSet := by
  classical
  exact ({e : G.edgeSet | leftGroup group e ∈ groups ∧ rightGroup group e ∈ groups}).toFinite.toFinset

@[simp] theorem mem_groupEdges [Finite V] {group : V → W} {groups : Finset W} {e : G.edgeSet} :
    e ∈ groupEdges G group groups ↔ leftGroup group e ∈ groups ∧ rightGroup group e ∈ groups :=
  Set.Finite.mem_toFinset _

theorem groupEdges_card_lt [Finite V] (hG : G.IsAcyclic) (group : V → W)
    (hFiber : ∀ w : W, Nat.card {v // group v = w} ≤ 2) (groups : Finset W)
    (hGroups : groups.Nonempty) :
    (groupEdges G group groups).card < 2 * groups.card := by
  rw [groupEdges, ← Set.ncard_eq_toFinset_card]
  exact card_groupEdges_lt hG group hFiber groups hGroups

theorem groupEdges_filter_card_lt [Finite V] [Fintype G.edgeSet] [DecidableEq W]
    (hG : G.IsAcyclic) (group : V → W) (hFiber : ∀ w : W, Nat.card {v // group v = w} ≤ 2)
    (groups : Finset W) (hGroups : groups.Nonempty) :
    (Finset.univ.filter (fun e : G.edgeSet =>
      leftGroup group e ∈ groups ∧ rightGroup group e ∈ groups)).card < 2 * groups.card := by
  have hEq : Finset.univ.filter (fun e : G.edgeSet =>
      leftGroup group e ∈ groups ∧ rightGroup group e ∈ groups) = groupEdges G group groups := by
    ext e
    simp
  rw [hEq]
  exact groupEdges_card_lt hG group hFiber groups hGroups

end HarmoniousTrees.RankedForest
