module

public import HarmoniousTrees.Compact.DensePathFill
public import HarmoniousTrees.Compact.DensePathSplit

@[expose] public section

/-! Put a mixture of ordinary and exceptional paths back in the given tree. -/

open Finset
open scoped Classical

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V I J U : Type*} {n : ℕ} [NeZero n]

theorem PathRows.combine {K L : Finset (ZMod n)} {m : ℕ} {v : ZMod n → Fin m → ZMod n}
    (rows : PathRows K L v) (old : U → ZMod n) (hOld : Function.Injective old)
    (hUnused : ∀ u, old u ∉ L) (start : I ≃ K) (slot : J → Fin m) (hs : Function.Injective slot) :
    Function.Injective (Sum.elim old (fun q : I × J => v (start q.1).val (slot q.2))) := by
  intro a b h
  rcases a with u | ⟨i,j⟩ <;> rcases b with w | ⟨k,l⟩
  · exact congrArg Sum.inl (hOld h)
  · change old u = v (start k).val (slot l) at h
    exact (hUnused u (h.symm ▸ rows.mem _ (start k).property (slot l))).elim
  · change v (start i).val (slot j) = old w at h
    exact (hUnused w (h ▸ rows.mem _ (start i).property (slot j))).elim
  · obtain ⟨a,b⟩ := rows.inj _ (start i).property _ (start k).property (slot j) (slot l) h
    exact congrArg Sum.inr (Prod.ext (start.injective (Subtype.ext a)) (hs b))

def pathInnerNumber (p : Fin 3 ⊕ Fin 2) : Fin 5 :=
  p.elim ![0,2,4] ![1,3]

theorem pathInnerNumber_injective : Function.Injective pathInnerNumber := by decide

theorem rainbow_from_dense_path_fill [Fintype V] (T : SimpleGraph V) (hN : Fintype.card V=n)
    {path : I × Fin 7 ↪ V} (split : DensePathGraphSplit T path)
    (old : split.old → ZMod n) (hOld : Function.Injective old)
    (K L C : Finset (ZMod n)) (start : I ≃ K)
    (hUpper : ∀ i, old (split.upper i)=(start i).val)
    (hLower : ∀ i, old (split.lower i)=(start i).val+3 • (2 : ZMod n))
    (hUnused : ∀ u, old u ∉ L)
    (hOldColour : Function.Injective (fun e => old (split.ends e).1+old (split.ends e).2))
    (hUnusedColour : ∀ e, old (split.ends e).1+old (split.ends e).2 ∉ C)
    (fill : DensePathFill K L C) :
    ∃ f : V → ZMod n, IsRainbowBijection T f ∧ ∀ u, f (split.vertices (.inl u))=old u := by
  let table := Sum.elim old (fun q : I × (Fin 3 ⊕ Fin 2) =>
    pathInner fill.value (start q.1).val (pathInnerNumber q.2))
  let f := table ∘ split.vertices.symm
  have hLab (p) : f (split.vertices p) = table p := by simp [f]
  have hTable : Function.Injective table := fill.inner.combine old hOld hUnused start
    pathInnerNumber pathInnerNumber_injective
  have hBij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hTable.comp split.vertices.symm.injective,hN.trans (ZMod.card n).symm⟩
  have hPath (i : I) (j : Fin 7) : f (path (i,j)) = fill.value (start i).val j := by
    rw [← split.path_vertices,hLab]
    fin_cases j
    · exact (hUpper i).trans (fill.upper _ (start i).property).symm
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact (hLower i).trans (fill.lower _ (start i).property).symm
  let sums := Sum.elim (fun e => old (split.ends e).1+old (split.ends e).2)
    (fun q : I × Fin 6 => pathSums fill.value (start q.1).val q.2)
  have hSums : Function.Injective sums :=
    fill.sums.combine _ hOldColour hUnusedColour start id Function.injective_id
  have hVal (p) : edgeSum f (split.edges p).val = sums p := by
    rcases p with e | ⟨i,j⟩
    · rw [split.old_edges,edgeSum_mk,hLab,hLab]; rfl
    · rw [split.path_edges,edgeSum_mk,hPath,hPath]; rfl
  refine ⟨f,⟨hBij,?_⟩,fun u => hLab (.inl u)⟩
  intro e he g hg h
  let a : T.edgeSet := ⟨e,he⟩
  let b : T.edgeSet := ⟨g,hg⟩
  change edgeSum f a.val = edgeSum f b.val at h
  rw [← split.edges.apply_symm_apply a,← split.edges.apply_symm_apply b,hVal,hVal] at h
  exact congrArg Subtype.val (split.edges.symm.injective (hSums h))

end
end HarmoniousTrees.CompactDense
