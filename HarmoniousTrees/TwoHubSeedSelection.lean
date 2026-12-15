module

public import HarmoniousTrees.TwoHubGraphSeed
public import HarmoniousTrees.TwoHubBranchWitness

@[expose] public section

/-! Select and orient the actual graph path and branch for each bounded
two-hub seed in the manuscript. -/

namespace HarmoniousTrees.TwoShift

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {g b a t : V}

structure HubSeedSubtree (G : SimpleGraph V) (g b : V) (bound : ℤ) where
  used : Set V
  radius : ℤ
  radius_le : radius ≤ bound
  tree : (G.induce used).IsTree
  seed : GraphHubSeed G g b used radius

private def HubPathSeed.reindex {k j : ℕ} {rows cols : List ℤ}
    (seed : HubPathSeed k rows cols) (h : k = j) : HubPathSeed j rows cols := h ▸ seed

private theorem HubPathSeed.reindex_radius {k j : ℕ} {rows cols : List ℤ}
    (seed : HubPathSeed k rows cols) (h : k = j) :
    (seed.reindex h).radius = seed.radius := by cases h; rfl

private theorem HubPathSeed.lengthen_radius {k : ℕ} {rows cols : List ℤ}
    (seed : HubPathSeed k rows cols) : seed.lengthen.radius = 4 * seed.radius := rfl

private theorem HubPathSeed.exists_lengthened {k : ℕ} {rows cols : List ℤ}
    (seed : HubPathSeed k rows cols) (j : ℕ) :
    ∃ result : HubPathSeed (k + 2 * j) rows cols, result.radius = 4 ^ j * seed.radius := by
  induction j with
  | zero =>
    exact ⟨seed.reindex (by omega), by simp [HubPathSeed.reindex_radius]⟩
  | succ j ih =>
    obtain ⟨prior, hPrior⟩ := ih
    refine ⟨prior.lengthen.reindex (by omega), ?_⟩
    rw [HubPathSeed.reindex_radius, HubPathSeed.lengthen_radius, hPrior, pow_succ]
    ring

private theorem pow_radius_bound {base : ℤ} {j length : ℕ}
    (hBase : base ≤ 4) (hj : j ≤ length) : 4 ^ j * base ≤ (4 : ℤ) ^ (length + 1) := by
  calc
    _ ≤ (4 : ℤ) ^ j * 4 := mul_le_mul_of_nonneg_left hBase (by positivity)
    _ = (4 : ℤ) ^ (j + 1) := (pow_succ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by decide) (by omega)

private theorem subtree_of_seed {k : ℕ} {rows cols : List ℤ}
    (seed : HubPathSeed k rows cols) {bound : ℤ} (hBound : seed.radius ≤ bound)
    (hG : G.IsAcyclic) (p : G.Walk g b) (hp : p.IsPath) (q : G.Walk a t) (hq : q.IsPath)
    (hDisj : p.support.Disjoint q.support.tail)
    (hOrder : p.length + 1 = k) (hExtra : q.length = rows.length)
    (i : ℕ) (attachLabel : ℤ) (hi : i ≤ p.length) (hA : p.getVert i = a)
    (hAttach : (0 :: seed.second :: seed.tail)[i]? = some attachLabel)
    (hCols : pathColours (attachLabel :: rows) = cols) :
    Nonempty (HubSeedSubtree G g b bound) := by
  have hAt : p.support[i]? = some a := by rw [← p.getVert_eq_support_getElem? hi, hA]
  have ha : a ∈ p.support := List.mem_iff_getElem?.mpr ⟨i, hAt⟩
  have hOrder' := p.length_support.trans hOrder
  have hLength' : q.support.tail.length = rows.length := by
    rw [List.length_tail, q.length_support]
    omega
  obtain ⟨result⟩ := graphSeed_of_path_and_branch seed hG p hp q hq hDisj hOrder' hLength'
    i attachLabel hAt hAttach hCols
  exact ⟨⟨seedVertices p q, seed.radius, hBound, seedVertices_isTree hG p q ha, result⟩⟩

private theorem subtree_of_bare_path {k : ℕ} (seed : HubPathSeed k [] [])
    (hG : G.IsAcyclic) (p : G.Walk g b) (hp : p.IsPath)
    (hOrder : p.length + 1 = k) (hBound : seed.radius ≤ (4 : ℤ) ^ (p.length + 1)) :
    Nonempty (HubSeedSubtree G g b ((4 : ℤ) ^ (p.length + 1))) :=
  subtree_of_seed seed hBound hG p hp (SimpleGraph.Walk.nil : G.Walk g g)
    SimpleGraph.Walk.IsPath.nil (by simp [SimpleGraph.Walk.support]) hOrder rfl 0 0
    (Nat.zero_le _) p.getVert_zero rfl rfl

private theorem short_subtree_on_oriented_path (hG : G.IsAcyclic) (p : G.Walk g b) (hp : p.IsPath)
    (hm : p.length = 2 ∨ p.length = 4) (i : ℕ) (hi : i ≤ p.length) (hi' : p.length ≤ 2 * i)
    {x t : V} (hx : x ∉ p.support) (ht : t ∉ p.support)
    (hix : G.Adj (p.getVert i) x) (hxt : G.Adj x t) :
    Nonempty (HubSeedSubtree G g b ((4 : ℤ) ^ (p.length + 1))) := by
  let q : G.Walk (p.getVert i) t := .cons hix (.cons hxt .nil)
  have hNot : p.getVert i ≠ t := fun he => ht (he ▸ p.getVert_mem_support i)
  have hq : q.IsPath := by
    apply SimpleGraph.Walk.IsPath.mk'
    simp [q, SimpleGraph.Walk.support_cons, hix.ne, hxt.ne, hNot]
  have hDisj : p.support.Disjoint q.support.tail := by
    intro w hw hqmem
    change w ∈ [x, t] at hqmem
    simpa [hx, ht] using List.mem_cons.mp hqmem |>.elim
      (fun h => hx (h ▸ hw)) (fun h => ht ((List.mem_singleton.mp h) ▸ hw))
  rcases hm with hm | hm
  · have hiCases : i = 1 ∨ i = 2 := by omega
    rcases hiCases with rfl | rfl
    · exact subtree_of_seed midpoint_two_edge_seed (by rw [hm]; decide) hG p hp q hq hDisj
        (by omega) rfl 1 2 hi rfl rfl rfl
    · exact subtree_of_seed endpoint_two_edge_seed (by rw [hm]; decide) hG p hp q hq hDisj
        (by omega) rfl 2 1 hi rfl rfl rfl
  · have hiCases : i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hiCases with rfl | rfl | rfl
    · have hDisj' : p.support.Disjoint hix.toWalk.support.tail := by
        intro w hw hm
        rw [hix.support_toWalk] at hm
        have he : w = x := List.mem_singleton.mp hm
        exact hx (he ▸ hw)
      exact subtree_of_seed midpoint_four_edge_seed (by rw [hm]; decide) hG p hp hix.toWalk
        hix.isPath_toWalk hDisj' (by omega) rfl 2 (-2) hi rfl rfl rfl
    · exact subtree_of_seed midpoint_two_edge_seed.lengthen (by rw [hm]; decide) hG p hp q hq hDisj
        (by omega) rfl 3 2 hi rfl rfl rfl
    · exact subtree_of_seed endpoint_two_edge_seed.lengthen (by rw [hm]; decide) hG p hp q hq hDisj
        (by omega) rfl 4 1 hi rfl rfl rfl

/-- Pick the appropriate bare path or short-branch seed. Reversing the path
places the selected branch in the half nearer the second hub. -/
theorem exists_hub_seed_subtree (hTree : G.IsTree) (p : G.Walk g b) (hp : p.IsPath) (hgb : g ≠ b)
    (hNonleaf : ∃ w ∉ p.support, ¬ (G.neighborSet w).Subsingleton) :
    Nonempty (HubSeedSubtree G g b ((4 : ℤ) ^ (p.length + 1))) ∨
      Nonempty (HubSeedSubtree G b g ((4 : ℤ) ^ (p.length + 1))) := by
  have hPositive : 0 < p.length := p.not_nil_iff_lt_length.mp (p.not_nil_of_ne hgb)
  by_cases hOdd : p.length % 2 = 1
  · let j := (p.length - 1) / 2
    have hOrder : p.length + 1 = 2 + 2 * j := by dsimp [j]; omega
    obtain ⟨seed, hRadius⟩ := edge_seed.exists_lengthened j
    exact Or.inl (subtree_of_bare_path seed hTree.isAcyclic p hp hOrder
      (hRadius ▸ pow_radius_bound (by decide) (by dsimp [j]; omega)))
  · by_cases hLarge : 6 ≤ p.length
    · let j := (p.length - 6) / 2
      have hOrder : p.length + 1 = 7 + 2 * j := by dsimp [j]; omega
      obtain ⟨seed, hRadius⟩ := six_edge_seed.exists_lengthened j
      exact Or.inl (subtree_of_bare_path seed hTree.isAcyclic p hp hOrder
        (hRadius ▸ pow_radius_bound (by decide) (by dsimp [j]; omega)))
    · have hm : p.length = 2 ∨ p.length = 4 := by omega
      obtain ⟨i, hi, x, t, hx, ht, hix, hxt⟩ := exists_off_spine_two_edge_branch hTree p hNonleaf
      by_cases hi' : p.length ≤ 2 * i
      · exact Or.inl (short_subtree_on_oriented_path hTree.isAcyclic p hp hm i hi hi' hx ht hix hxt)
      · let j := p.length - i
        have hj : j ≤ p.reverse.length := by rw [SimpleGraph.Walk.length_reverse]; omega
        have hj' : p.reverse.length ≤ 2 * j := by rw [SimpleGraph.Walk.length_reverse]; dsimp [j]; omega
        have hm' : p.reverse.length = 2 ∨ p.reverse.length = 4 := by simpa using hm
        have ha : p.reverse.getVert j = p.getVert i := by
          rw [SimpleGraph.Walk.getVert_reverse, show p.length - j = i by dsimp [j]; omega]
        have hOpp := short_subtree_on_oriented_path hTree.isAcyclic p.reverse hp.reverse hm' j hj hj'
          (by simpa using hx) (by simpa using ht) (ha.symm ▸ hix) hxt
        exact Or.inr (by simpa using hOpp)

end HarmoniousTrees.TwoShift
