module

public import HarmoniousTrees.Compact.ForestMarking
public import HarmoniousTrees.RootedOrientation

@[expose] public section

/-! The earlier-neighbour bounds for the palette's marked-then-downward exposure. -/

namespace HarmoniousTrees.Compact

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Away from the marks, the earlier neighbours are the parent and the already
marked children. Under the closure property this gives at most two tests. -/
theorem earlierNeighbours_le_marked_children (T : SimpleGraph V) [DecidableRel T.Adj]
    (parent : V → Option V) (depth : V → ℕ)
    (hOrientation : ∀ u v, T.Adj u v → parent u = some v ∨ parent v = some u)
    (hDepth : ∀ u v, parent u = some v → depth v < depth u)
    (marked old : Finset V) (v : V) (hEarlier : ∀ u ∈ old, u ∉ marked → depth u ≤ depth v) :
    (old.filter (T.Adj v)).card ≤ 1 + (markedChildren parent marked v).card := by
  classical
  let up := (univ : Finset V).filter (fun u => parent v = some u)
  have hUp : up.card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu x hx
    exact Option.some.inj ((mem_filter.mp hu).2.symm.trans (mem_filter.mp hx).2)
  have hSub : old.filter (T.Adj v) ⊆ up ∪ markedChildren parent marked v := by
    intro u hu
    obtain ⟨huOld, huAdj⟩ := mem_filter.mp hu
    rcases hOrientation v u huAdj with hUp | hDown
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hUp⟩)
    · have huMarked : u ∈ marked := by
        by_contra h
        exact (not_lt_of_ge (hEarlier u huOld h)) (hDepth u v hDown)
      exact mem_union_right _ (mem_filter.mpr ⟨huMarked, hDown⟩)
  exact (card_le_card hSub).trans ((card_union_le _ _).trans (Nat.add_le_add_right hUp _))

theorem rootedForest_parent_orientation {T : SimpleGraph V} (hT : T.IsTree) (root : V) :
    ∃ parent : {v : V // v ≠ root} → Option {v : V // v ≠ root},
      (∀ u v, T.Adj u.val v.val → parent u = some v ∨ parent v = some u) ∧
      ∀ u v, parent u = some v → T.dist v.val root < T.dist u.val root := by
  classical
  let O := RootedOrientation.ofTree hT root
  let parent (u : {v : V // v ≠ root}) : Option {v : V // v ≠ root} :=
    if hp : O.parent u ≠ root then some ⟨O.parent u, hp⟩ else none
  have hParent (u v : {v : V // v ≠ root}) : parent u = some v ↔ O.parent u = v.val := by
    by_cases hu : O.parent u ≠ root
    · simp only [parent, dite_eq_left hu, Option.some.injEq, Subtype.ext_iff]
    · have he := not_ne_iff.mp hu
      simp [parent, he, Ne.symm v.property]
  refine ⟨parent, ?_, ?_⟩
  · intro u v hAd
    let e : T.edgeSet := ⟨s(u.val, v.val), hAd⟩
    obtain ⟨x, hx, _⟩ := O.edge_is_parent_edge hT e
    have hEq : s(x.val, O.parent x) = s(u.val, v.val) := congrArg Subtype.val hx
    rcases (Sym2.mk_eq_mk_iff (p := (x.val, O.parent x)) (q := (u.val, v.val))).mp hEq with he | he
    · have hxU : x = u := Subtype.ext (congrArg Prod.fst he)
      subst x
      exact Or.inl ((hParent u v).mpr (congrArg Prod.snd he))
    · have hxV : x = v := Subtype.ext (congrArg Prod.fst he)
      subst x
      exact Or.inr ((hParent v u).mpr (congrArg Prod.snd he))
  · intro u v h
    have he := O.parentDistance u
    rw [(hParent u v).mp h] at he
    omega

end HarmoniousTrees.Compact
