module

public import HarmoniousTrees.BoundedSkeletonGraph

@[expose] public section

/-! Removing the two reserved direct-leaf sets preserves the hub path.
Its order remains bounded by the number of original nonleaves. -/

namespace HarmoniousTrees

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {g b : V}

def twoHubCore (G : SimpleGraph V) (g b : V) : Set V :=
  (leafNeighbours G g ∪ leafNeighbours G b)ᶜ

theorem leafNeighbours_disjoint_of_ne (hgb : g ≠ b) :
    Disjoint (leafNeighbours G g) (leafNeighbours G b) :=
  Set.disjoint_left.mpr (fun _ hg hb => hgb (hg.2 _ hb.1).symm)

theorem skeleton_subset_twoHubCore :
    skeletonVertices G ⊆ twoHubCore G g b := by
  rintro w hw (h | h)
  · exact leaf_outside_skeleton h hw
  · exact leaf_outside_skeleton h hw

theorem twoHubCore_isTree (hTree : G.IsTree) (hg : g ∈ skeletonVertices G) :
    (G.induce (twoHubCore G g b)).IsTree := by
  apply induce_compl_leaves_isTree hTree (leafNeighbours G g ∪ leafNeighbours G b)
  · exact ⟨g, skeleton_subset_twoHubCore hg⟩
  · rintro w (h | h)
    · exact h.subsingleton_neighborSet
    · exact h.subsingleton_neighborSet

theorem card_twoHubCore [Finite V] (hgb : g ≠ b) :
    Nat.card (twoHubCore G g b) + (leafNeighbours G g).ncard + (leafNeighbours G b).ncard =
      Nat.card V := by
  change (twoHubCore G g b).ncard + (leafNeighbours G g).ncard + (leafNeighbours G b).ncard = _
  rw [add_assoc, ← Set.ncard_union_eq (leafNeighbours_disjoint_of_ne hgb)]
  exact Set.ncard_compl_add_ncard _

/-- The original nonleaves, regarded as vertices of the graph after pruning
the reserved leaves. -/
def retainedSkeleton (G : SimpleGraph V) (g b : V) : Set (twoHubCore G g b) :=
  {w | w.val ∈ skeletonVertices G}

/-- The retained skeleton carries exactly the original skeleton graph. -/
def retainedSkeletonIso (G : SimpleGraph V) (g b : V) :
    (G.induce (twoHubCore G g b)).induce (retainedSkeleton G g b) ≃g G.induce (skeletonVertices G) where
  toFun w := ⟨w.val.val, w.property⟩
  invFun w := ⟨⟨w.val, skeleton_subset_twoHubCore w.property⟩, w.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem card_retainedSkeleton :
    Nat.card (retainedSkeleton G g b) = Nat.card (skeletonVertices G) :=
  Nat.card_congr (retainedSkeletonIso G g b).toEquiv

theorem retainedSkeleton_isTree (hTree : G.IsTree) (hg : g ∈ skeletonVertices G) :
    ((G.induce (twoHubCore G g b)).induce (retainedSkeleton G g b)).IsTree :=
  (retainedSkeletonIso G g b).isTree_iff.mpr (skeleton_isTree hTree hg)

/-- Each retained vertex outside the original skeleton is a direct leaf
whose owner also survives pruning. -/
theorem outside_retainedSkeleton_leaf_at_retainedSkeleton (hTree : G.IsTree) (hg : g ∈ skeletonVertices G)
    {w : twoHubCore G g b} (hw : w ∉ retainedSkeleton G g b) :
    ∃ owner : retainedSkeleton G g b, IsLeafAt (G.induce (twoHubCore G g b)) w owner.val ∧
      IsLeafAt G w.val owner.val.val := by
  obtain ⟨u, hu, hLeaf⟩ := outside_skeleton_leaf_at_skeleton hTree.connected hg hw
  let owner : retainedSkeleton G g b := ⟨⟨u, skeleton_subset_twoHubCore hu⟩, hu⟩
  exact ⟨owner, ⟨hLeaf.1, fun _ ha => Subtype.ext (hLeaf.2 _ ha)⟩, hLeaf⟩

theorem path_getVert_mem_skeleton (p : G.Walk g b) (hp : p.IsPath)
    (hg : g ∈ skeletonVertices G) (hb : b ∈ skeletonVertices G)
    {i : ℕ} (hi : i ≤ p.length) : p.getVert i ∈ skeletonVertices G := by
  by_cases hzero : i = 0
  · subst i
    simpa only [p.getVert_zero] using hg
  by_cases hend : i = p.length
  · subst i
    simpa only [p.getVert_length] using hb
  have hPrev : G.Adj (p.getVert (i - 1)) (p.getVert i) := by
    simpa only [show i - 1 + 1 = i by omega] using p.adj_getVert_succ (i := i - 1) (by omega)
  have hNext : G.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ (by omega)
  intro hSingle
  have hEq := hp.getVert_injOn (show i - 1 ≤ p.length by omega)
    (show i + 1 ≤ p.length by omega) (hSingle hPrev.symm hNext)
  omega

theorem path_order_le_skeleton [Finite V] (p : G.Walk g b) (hp : p.IsPath)
    (hg : g ∈ skeletonVertices G) (hb : b ∈ skeletonVertices G) :
    p.length + 1 ≤ Nat.card (skeletonVertices G) := by
  let embed (i : Fin (p.length + 1)) : skeletonVertices G :=
    ⟨p.getVert i.val, path_getVert_mem_skeleton p hp hg hb (by omega)⟩
  have hInj : Function.Injective embed := by
    intro i j h
    exact Fin.ext (hp.getVert_injOn (show i.val ≤ p.length by omega)
      (show j.val ≤ p.length by omega) (congrArg Subtype.val h))
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective embed hInj

theorem induced_path_order_le_original_skeleton [Finite V] {used : Set V} {u v : used}
    (p : (G.induce used).Walk u v) (hp : p.IsPath)
    (hu : u.val ∈ skeletonVertices G) (hv : v.val ∈ skeletonVertices G) :
    p.length + 1 ≤ Nat.card (skeletonVertices G) := by
  let lift := (SimpleGraph.Embedding.induce (G := G) used).toHom
  have hPath : (p.map lift).IsPath := hp.map Subtype.val_injective
  simpa only [Walk.length_map] using path_order_le_skeleton (p.map lift) hPath hu hv

/-- Without the reserved leaves, every retained vertex other than the hubs
still has all its original neighbours. -/
theorem subsingleton_neighbours_of_twoHubCore {w : twoHubCore G g b}
    (hwg : w.val ≠ g) (hwb : w.val ≠ b)
    (hSmall : ((G.induce (twoHubCore G g b)).neighborSet w).Subsingleton) :
    (G.neighborSet w.val).Subsingleton := by
  have hMem (x : V) (ha : G.Adj w.val x) : x ∈ twoHubCore G g b := by
    rintro (hx | hx)
    · exact hwg (hx.2 _ ha.symm)
    · exact hwb (hx.2 _ ha.symm)
  intro u hu v hv
  have he : (⟨u, hMem u hu⟩ : twoHubCore G g b) = ⟨v, hMem v hv⟩ := hSmall hu hv
  exact congrArg Subtype.val he

/-- If the pruned tree is a caterpillar along the hub path, the original tree
is also a caterpillar along the lifted path. -/
theorem off_path_subsingleton_of_twoHubCore
    {g' b' : twoHubCore G g b} (hg : g'.val = g) (hb : b'.val = b)
    (p : (G.induce (twoHubCore G g b)).Walk g' b')
    (hOff : ∀ w ∉ p.support, ((G.induce (twoHubCore G g b)).neighborSet w).Subsingleton) :
    let original := p.map (SimpleGraph.Embedding.induce (G := G) (twoHubCore G g b)).toHom
    ∀ w ∉ original.support, (G.neighborSet w).Subsingleton := by
  intro original w hOutside
  by_cases hw : w ∈ twoHubCore G g b
  · let w' : twoHubCore G g b := ⟨w, hw⟩
    have hOutside' : w' ∉ p.support := by
      intro he
      apply hOutside
      change w ∈ (p.map _).support
      rw [Walk.support_map]
      exact List.mem_map_of_mem he
    have hFirst : w ≠ g := by
      intro he
      exact hOutside' ((Subtype.ext (he.trans hg.symm) : w' = g') ▸ p.start_mem_support)
    have hSecond : w ≠ b := by
      intro he
      exact hOutside' ((Subtype.ext (he.trans hb.symm) : w' = b') ▸ p.end_mem_support)
    exact subsingleton_neighbours_of_twoHubCore hFirst hSecond (hOff w' hOutside')
  · have hLeaf : w ∈ leafNeighbours G g ∪ leafNeighbours G b := not_not.mp hw
    exact hLeaf.elim IsLeafAt.subsingleton_neighborSet IsLeafAt.subsingleton_neighborSet

end HarmoniousTrees
