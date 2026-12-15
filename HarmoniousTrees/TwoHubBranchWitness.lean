module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

@[expose] public section

/-! If a nonleaf lies outside a spine, some spine vertex starts a two-edge
branch whose two following vertices lie outside that spine. -/

namespace HarmoniousTrees

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private theorem two_edge_walk_isPath {a x t : V} (hax : G.Adj a x) (hxt : G.Adj x t)
    (hat : a ≠ t) : (Walk.cons hax (Walk.cons hxt .nil)).IsPath := by
  simp [Walk.isPath_def, hax.ne, hxt.ne, hat]

private theorem eq_of_two_spine_neighbors (hG : G.IsAcyclic) {g b w a c : V}
    (p : G.Walk g b) (hw : w ∉ p.support) (ha : a ∈ p.support) (hc : c ∈ p.support)
    (haw : G.Adj a w) (hwc : G.Adj w c) : a = c := by
  classical
  by_contra hac
  obtain ⟨r, hr⟩ := p.connected_induce_support.exists_isPath ⟨a, ha⟩ ⟨c, hc⟩
  let forget : G.induce {v | v ∈ p.support} →g G :=
    ⟨Subtype.val, fun h => h⟩
  have hrUp : (r.map forget).IsPath := hr.map (f := forget) Subtype.val_injective
  let viaW : G.Walk a c := .cons haw (.cons hwc .nil)
  have hViaW : viaW.IsPath := two_edge_walk_isPath haw hwc hac
  have hEq : viaW = r.map forget :=
    congrArg Subtype.val ((hG.subsingleton_path a c).elim ⟨viaW, hViaW⟩ ⟨_, hrUp⟩)
  have hwViaW : w ∈ viaW.support := by simp [viaW]
  have hwUp : w ∈ (r.map forget).support := hEq ▸ hwViaW
  rw [Walk.support_map] at hwUp
  obtain ⟨v, -, hv⟩ := List.mem_map.mp hwUp
  exact hw (hv ▸ v.property)

private theorem walk_toward_spine {g b w : V} (p : G.Walk g b) (r : G.Walk w g)
    (hw : w ∉ p.support) :
    (∃ a ∈ p.support, G.Adj a w) ∨
      ∃ a ∈ p.support, ∃ x t, x ∉ p.support ∧ t ∉ p.support ∧ G.Adj a x ∧ G.Adj x t := by
  classical
  induction r with
  | nil => exact (hw p.start_mem_support).elim
  | @cons u v _ huv _ ih =>
      by_cases hv : v ∈ p.support
      · exact Or.inl ⟨v, hv, huv.symm⟩
      · rcases ih p hv with ⟨a, ha, hav⟩ | hBranch
        · exact Or.inr ⟨a, ha, v, u, hv, hw, hav, huv.symm⟩
        · exact Or.inr hBranch

theorem exists_off_spine_two_edge_branch (hTree : G.IsTree) {g b : V} (p : G.Walk g b)
    (hNonleaf : ∃ w ∉ p.support, ¬ (G.neighborSet w).Subsingleton) :
    ∃ i ≤ p.length, ∃ x t, x ∉ p.support ∧ t ∉ p.support ∧
      G.Adj (p.getVert i) x ∧ G.Adj x t := by
  classical
  have hBranch : ∃ a ∈ p.support, ∃ x t,
      x ∉ p.support ∧ t ∉ p.support ∧ G.Adj a x ∧ G.Adj x t := by
    obtain ⟨w, hw, hNonleaf⟩ := hNonleaf
    obtain ⟨r⟩ := hTree.connected w g
    rcases walk_toward_spine p r hw with ⟨a, ha, haw⟩ | hBranch
    · obtain ⟨v, hv, z, hz, hvz⟩ := Set.not_subsingleton_iff.mp hNonleaf
      have ht : ∃ t, G.Adj w t ∧ t ≠ a := by
        by_cases hva : v = a
        · exact ⟨z, hz, fun hza => hvz (hva.trans hza.symm)⟩
        · exact ⟨v, hv, hva⟩
      obtain ⟨t, hwt, hta⟩ := ht
      have htOutside : t ∉ p.support :=
        fun ht => hta (eq_of_two_spine_neighbors hTree.isAcyclic p hw ha ht haw hwt).symm
      exact ⟨a, ha, w, t, hw, htOutside, haw, hwt⟩
    · exact hBranch
  obtain ⟨a, ha, x, t, hx, ht, hax, hxt⟩ := hBranch
  obtain ⟨i, hi, hib⟩ := Walk.mem_support_iff_exists_getVert.mp ha
  exact ⟨i, hib, x, t, hx, ht, hi ▸ hax, hxt⟩

theorem exists_off_spine_two_edge_path (hTree : G.IsTree) {g b : V} (p : G.Walk g b)
    (hNonleaf : ∃ w ∉ p.support, ¬ (G.neighborSet w).Subsingleton) :
    ∃ i ≤ p.length, ∃ t, ∃ q : G.Walk (p.getVert i) t,
      q.length = 2 ∧ q.IsPath ∧ ∀ v ∈ q.support.tail, v ∉ p.support := by
  obtain ⟨i, hi, x, t, hx, ht, hix, hxt⟩ := exists_off_spine_two_edge_branch hTree p hNonleaf
  have hit : p.getVert i ≠ t := by
    rintro rfl
    exact ht (p.getVert_mem_support i)
  refine ⟨i, hi, t, .cons hix (.cons hxt .nil), rfl, two_edge_walk_isPath hix hxt hit, ?_⟩
  intro v hv
  simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons,
    List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact hx
  · exact ht

end HarmoniousTrees
