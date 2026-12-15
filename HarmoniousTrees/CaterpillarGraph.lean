module

public import HarmoniousTrees.CaterpillarOrder
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Chord

@[expose] public section

/-! A path containing every nonleaf gives a chronological caterpillar order. -/

namespace HarmoniousTrees

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private theorem add_caterpillar_leaves_finset [DecidableEq V] {x : V}
    {used : Set V} {edges : Set (V × V)} (prior : CaterpillarOrder V used edges x)
    (leaves : Finset V) (fresh : ∀ y ∈ leaves, y ∉ used) :
    ∃ nextEdges, CaterpillarOrder V (used ∪ ↑leaves) nextEdges x ∧
      edges ⊆ nextEdges ∧ ∀ y ∈ leaves, (x, y) ∈ nextEdges := by
  induction leaves using Finset.induction_on with
  | empty =>
      simpa using (show ∃ nextEdges, CaterpillarOrder V used nextEdges x ∧
        edges ⊆ nextEdges from ⟨edges, prior, Set.Subset.rfl⟩)
  | @insert y leaves hy ih =>
      obtain ⟨nextEdges, nextOrder, hEdges, hLeaves⟩ :=
        ih fun z hz => fresh z (Finset.mem_insert_of_mem hz)
      have hyFresh : y ∉ used ∪ (↑leaves : Set V) :=
        fun hyUsed => hyUsed.elim (fresh y (Finset.mem_insert_self y leaves)) hy
      have hUsed : insert y (used ∪ (↑leaves : Set V)) =
          used ∪ (↑(insert y leaves) : Set V) := by
        ext z
        simp only [Set.mem_insert_iff, Set.mem_union, Finset.mem_coe, Finset.mem_insert]
        tauto
      refine ⟨insert (x, y) nextEdges, hUsed ▸ .leaf hyFresh nextOrder,
        fun e he => Set.mem_insert_of_mem _ (hEdges he), ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hLeaves z hz)

private theorem add_caterpillar_leaves [Fintype V] {x : V}
    {used leaves : Set V} {edges : Set (V × V)} (prior : CaterpillarOrder V used edges x)
    (fresh : ∀ y ∈ leaves, y ∉ used) :
    ∃ nextEdges, CaterpillarOrder V (used ∪ leaves) nextEdges x ∧
      edges ⊆ nextEdges ∧ ∀ y ∈ leaves, (x, y) ∈ nextEdges := by
  classical
  simpa using add_caterpillar_leaves_finset prior leaves.toFinset (by simpa using fresh)

private theorem advance_caterpillar_spine [Fintype V] {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (L : V → Set V)
    (hOutside : ∀ x y, y ∈ L x → y ∉ p.support)
    (hSeparate : ∀ x z, x ≠ z → Disjoint (L x) (L z))
    {used : Set V} {edges : Set (V × V)} (prior : CaterpillarOrder V used edges a)
    (hCurrent : a ∈ used) (hFuture : ∀ y ∈ used, y ∈ p.support → y = a)
    (hFutureLeaves : ∀ y ∈ used, ∀ x ∈ p.support, y ∉ L x) :
    ∃ done finished, CaterpillarOrder V done finished b ∧
      used ⊆ done ∧ edges ⊆ finished ∧
      (∀ x ∈ p.support, x ∈ done) ∧
      (∀ e ∈ p.edges, ∃ uv ∈ finished, s(uv.1, uv.2) = e) ∧
      (∀ x ∈ p.support, ∀ y ∈ L x, y ∈ done ∧ (x, y) ∈ finished) := by
  classical
  induction p generalizing used edges with
  | @nil a =>
      obtain ⟨mid, hMid, hOldEdges, hLeafEdges⟩ := add_caterpillar_leaves prior
        fun y hy hyOld => hFutureLeaves y hyOld a (by simp) hy
      refine ⟨used ∪ L a, mid, hMid, Set.subset_union_left, hOldEdges, ?_, ?_, ?_⟩
      · intro x hx
        have hxa : x = a := by simpa using hx
        subst x
        exact Or.inl hCurrent
      · simp
      · intro x hx y hy
        have hxa : x = a := by simpa using hx
        subst x
        exact ⟨Or.inr hy, hLeafEdges y hy⟩
  | @cons x z b adj tail ih =>
      have hPath := (Walk.cons_isPath_iff adj tail).mp hp
      obtain ⟨mid, hMid, hOldEdges, hLeafEdges⟩ := add_caterpillar_leaves prior
        fun y hy hyOld => hFutureLeaves y hyOld x (by simp) hy
      have hzSpine : z ∈ (tail.cons adj).support :=
        tail.support_subset_support_cons adj tail.start_mem_support
      have hzFresh : z ∉ used ∪ L x := by
        intro hz
        rcases hz with hzUsed | hzLeaf
        · exact adj.ne' (hFuture z hzUsed hzSpine)
        · exact hOutside x z hzLeaf hzSpine
      have hTailOrder : CaterpillarOrder V (insert z (used ∪ L x))
          (insert (x, z) mid) z := .advance hzFresh hMid
      have hTailFuture : ∀ y ∈ insert z (used ∪ L x),
          y ∈ tail.support → y = z := by
        intro y hy hyTail
        rcases Set.mem_insert_iff.mp hy with rfl | hyOld
        · rfl
        rcases hyOld with hyUsed | hyLeaf
        · have hyx := hFuture y hyUsed (tail.support_subset_support_cons adj hyTail)
          subst y
          exact (hPath.2 hyTail).elim
        · exact (hOutside x y hyLeaf
            (tail.support_subset_support_cons adj hyTail)).elim
      have hTailFutureLeaves : ∀ y ∈ insert z (used ∪ L x),
          ∀ w ∈ tail.support, y ∉ L w := by
        intro y hy w hw hyLeaf
        rcases Set.mem_insert_iff.mp hy with rfl | hyOld
        · exact hOutside w y hyLeaf hzSpine
        rcases hyOld with hyUsed | hyMid
        · exact hFutureLeaves y hyUsed w (tail.support_subset_support_cons adj hw) hyLeaf
        · have hxw : x ≠ w := by
            rintro rfl
            exact hPath.2 hw
          exact Set.disjoint_left.mp (hSeparate x w hxw) hyMid hyLeaf
      obtain ⟨done, finished, hOrder, hUsed, hEdges, hTail, hTailEdges, hTailLeaves⟩ :=
        ih hPath.1 (fun w y hy hyTail =>
          hOutside w y hy (tail.support_subset_support_cons adj hyTail))
          hTailOrder (Set.mem_insert _ _) hTailFuture hTailFutureLeaves
      have hOldUsed : used ⊆ done := fun y hy => hUsed (Set.mem_insert_of_mem _ (Or.inl hy))
      have hMidEdges : mid ⊆ finished := fun _ he => hEdges (Set.mem_insert_of_mem _ he)
      refine ⟨done, finished, hOrder, hOldUsed, hOldEdges.trans hMidEdges, ?_, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hOldUsed hCurrent
        · exact hTail w hw
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨(x, z), hEdges (Set.mem_insert _ _), rfl⟩
        · exact hTailEdges e he
      · intro w hw y hy
        rcases List.mem_cons.mp hw with rfl | hw
        · exact ⟨hUsed (Set.mem_insert_of_mem _ (Or.inr hy)), hMidEdges (hLeafEdges y hy)⟩
        · exact hTailLeaves w hw y hy

private theorem tree_walk_chordless (hG : G.IsAcyclic) {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) : p.IsChordless := by
  rw [Walk.isChordless_iff_forall_mem_edges]
  induction p with
  | @nil a =>
      intro u v hu hv hadj
      have hu' : u = a := by simpa using hu
      have hv' : v = a := by simpa using hv
      exact (hadj.ne (hu'.trans hv'.symm)).elim
  | @cons x z b head tail ih =>
      intro u v hu hv hadj
      by_cases hu' : u = x
      · subst u
        have hv' : v = z := by
          simpa only [Walk.snd_cons] using hG.eq_snd_of_adj_start hp hadj hv
        subst v
        exact List.mem_cons_self
      by_cases hv' : v = x
      · subst v
        have hu'' : u = z := by
          simpa only [Walk.snd_cons] using hG.eq_snd_of_adj_start hp hadj.symm hu
        subst u
        rw [Sym2.eq_swap]
        exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (ih ((Walk.cons_isPath_iff head tail).mp hp).1
        ((List.mem_cons.mp hu).resolve_left hu') ((List.mem_cons.mp hv).resolve_left hv') hadj)

private theorem outside_spine_adjacent_to_spine (hG : G.Connected) {a b u v : V}
    (p : G.Walk a b) (hleaf : ∀ w ∉ p.support, (G.neighborSet w).Subsingleton)
    (hu : u ∉ p.support) (hadj : G.Adj u v) : v ∈ p.support := by
  have hua : u ≠ a := by
    rintro rfl
    exact hu p.start_mem_support
  obtain ⟨q, hq⟩ := hG.preconnected.exists_isPath u a
  have hqNonempty : ¬q.Nil := Walk.not_nil_of_ne hua
  have huSnd := q.adj_snd hqNonempty
  have hvSnd : q.snd = v := hleaf u hu huSnd hadj
  by_contra hv
  have hva : v ≠ a := by
    rintro rfl
    exact hv p.start_mem_support
  have hvSupport : v ∈ q.support := hvSnd ▸ List.mem_of_mem_tail (q.snd_mem_tail_support hqNonempty)
  exact hq.isTrail.notMem_support_of_subsingleton_neighborSet hadj.ne' hva (hleaf v hv) hvSupport

theorem caterpillar_order_of_hub_path [Fintype V] {g b : V}
    (hG : G.IsTree) (p : G.Walk g b) (hp : p.IsPath)
    (hleaf : ∀ v ∉ p.support, (G.neighborSet v).Subsingleton) :
    ∃ edges : Set (V × V), CaterpillarOrder V Set.univ edges b ∧
      ∀ e ∈ G.edgeSet, ∃ uv ∈ edges, s(uv.1, uv.2) = e := by
  let L := fun x : V => {y : V | y ∉ p.support ∧ G.Adj x y}
  have hSeparate : ∀ x z, x ≠ z → Disjoint (L x) (L z) := by
    intro x z hne
    exact Set.disjoint_left.mpr fun y (hx : y ∉ p.support ∧ G.Adj x y)
      (hz : y ∉ p.support ∧ G.Adj z y) => hne (hleaf y hx.1 hx.2.symm hz.2.symm)
  obtain ⟨done, edges, hOrder, -, -, hSpine, hSpineEdges, hLeafEdges⟩ :=
    advance_caterpillar_spine p hp L (fun _ _ hy => hy.1) hSeparate (.start g)
      (Set.mem_singleton _) (fun _ hy _ => hy)
      (fun y hy _ _ hya => hya.1 (show y ∈ p.support from hy ▸ p.start_mem_support))
  have hDone : done = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ p.support
    · exact hSpine y hy
    have hyg : y ≠ g := by
      rintro rfl
      exact hy p.start_mem_support
    obtain ⟨q⟩ := hG.connected y g
    have hadj := q.adj_snd (Walk.not_nil_of_ne hyg)
    have hx := outside_spine_adjacent_to_spine hG.connected p hleaf hy hadj
    exact (hLeafEdges _ hx y ⟨hy, hadj.symm⟩).1
  refine ⟨edges, hDone ▸ hOrder, ?_⟩
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
      have hadj : G.Adj x y := he
      by_cases hx : x ∈ p.support
      · by_cases hy : y ∈ p.support
        · exact hSpineEdges _ ((tree_walk_chordless hG.isAcyclic p hp).mem_edges hx hy hadj)
        · exact ⟨(x, y), (hLeafEdges x hx y ⟨hy, hadj⟩).2, rfl⟩
      · have hy := outside_spine_adjacent_to_spine hG.connected p hleaf hx hadj
        exact ⟨(y, x), (hLeafEdges y hy x ⟨hx, hadj.symm⟩).2, Sym2.eq_swap⟩

end HarmoniousTrees
