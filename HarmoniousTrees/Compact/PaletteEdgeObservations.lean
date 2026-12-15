module

public import HarmoniousTrees.Compact.PaletteSchedule

@[expose] public section

/-! Identify exactly which physical edges appear at an independent vertex batch. -/

namespace HarmoniousTrees.Compact

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def paletteExposedEdges (T : SimpleGraph V) [DecidableRel T.Adj] (sites : Finset V) : Finset (Sym2 V) :=
  T.edgeFinset.filter (fun e => e.toFinset ⊆ sites)

theorem mem_paletteExposedEdges (T : SimpleGraph V) [DecidableRel T.Adj] (sites : Finset V) (a b : V) :
    s(a, b) ∈ paletteExposedEdges T sites ↔ T.Adj a b ∧ a ∈ sites ∧ b ∈ sites := by
  simp only [paletteExposedEdges, mem_filter, T.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.toFinset_mk_eq,
    insert_subset_iff, singleton_subset_iff]

def paletteBatchEdge (T : SimpleGraph V) (old new : Finset V) (e : BatchEdges T old new) : Sym2 V :=
  s(e.val.1.val, e.val.2.val)

theorem paletteBatchEdge_injective (T : SimpleGraph V) (old new : Finset V)
    (hDisj : Disjoint old new) : Function.Injective (paletteBatchEdge T old new) := by
  intro e f he
  rcases (Sym2.mk_eq_mk_iff (p := (e.val.1.val, e.val.2.val)) (q := (f.val.1.val, f.val.2.val))).mp he with h | h
  · exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))
  · have hSwap : e.val.1.val = f.val.2.val := congrArg Prod.fst h
    have hMem := e.val.1.property
    rw [hSwap] at hMem
    exact (disjoint_left.mp hDisj f.val.2.property hMem).elim

theorem paletteExposedEdges_union (T : SimpleGraph V) [DecidableRel T.Adj] (old new : Finset V)
    (hDisj : Disjoint old new) (hIndependent : ∀ a ∈ new, ∀ b ∈ new, ¬ T.Adj a b) :
    let edges := (univ : Finset (BatchEdges T old new)).image (paletteBatchEdge T old new)
    paletteExposedEdges T (old ∪ new) = paletteExposedEdges T old ∪ edges ∧
      Disjoint (paletteExposedEdges T old) edges := by
  classical
  intro edges
  constructor
  · ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      constructor
      · intro h
        obtain ⟨hAdj, hx, hy⟩ := (mem_paletteExposedEdges T (old ∪ new) x y).mp h
        rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
        · exact mem_union_left _ ((mem_paletteExposedEdges T old x y).mpr ⟨hAdj, hx, hy⟩)
        · let e : BatchEdges T old new := ⟨(⟨y, hy⟩, ⟨x, hx⟩), hAdj.symm⟩
          exact mem_union_right _ (mem_image.mpr ⟨e, mem_univ _, Sym2.eq_swap⟩)
        · let e : BatchEdges T old new := ⟨(⟨x, hx⟩, ⟨y, hy⟩), hAdj⟩
          exact mem_union_right _ (mem_image.mpr ⟨e, mem_univ _, rfl⟩)
        · exact (hIndependent x hx y hy hAdj).elim
      · intro h
        rcases mem_union.mp h with h | h
        · obtain ⟨hAdj, hx, hy⟩ := (mem_paletteExposedEdges T old x y).mp h
          exact (mem_paletteExposedEdges T (old ∪ new) x y).mpr
            ⟨hAdj, mem_union_left _ hx, mem_union_left _ hy⟩
        · obtain ⟨e, _, he⟩ := mem_image.mp h
          rw [← he]
          exact (mem_paletteExposedEdges T (old ∪ new) _ _).mpr
            ⟨e.property, mem_union_right _ e.val.1.property, mem_union_left _ e.val.2.property⟩
  · apply disjoint_left.mpr
    intro e he hnew
    obtain ⟨f, _, rfl⟩ := mem_image.mp hnew
    have hOld := (mem_paletteExposedEdges T old _ _).mp he
    exact disjoint_left.mp hDisj hOld.2.1 f.val.1.property

theorem paletteExposedEdges_colours {G : Type*} [AddCommGroup G] [DecidableEq G]
    (T : SimpleGraph V) [DecidableRel T.Adj] (sites : Finset V) (label : V → G) :
    (paletteExposedEdges T sites).image (edgeSum label) = batchOldColours T sites label := by
  ext c
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := mem_image.mp h
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨hab, ha, hb⟩ := (mem_paletteExposedEdges T sites a b).mp he
      exact mem_image.mpr ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩
  · intro h
    obtain ⟨⟨a, b⟩, hPair, rfl⟩ := mem_image.mp h
    obtain ⟨hMem, hab⟩ := mem_filter.mp hPair
    obtain ⟨ha, hb⟩ := mem_product.mp hMem
    exact mem_image.mpr ⟨s(a, b), (mem_paletteExposedEdges T sites a b).mpr ⟨hab, ha, hb⟩, rfl⟩

end HarmoniousTrees.Compact
