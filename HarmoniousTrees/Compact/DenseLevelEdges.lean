module

public import HarmoniousTrees.Compact.DenseForestGeometry

@[expose] public section

/-! Ordinary vertices have one earlier actual edge, and exceptions have at most two. -/

open Finset
open scoped Classical

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem dense_level_earlier_neighbours (T : SimpleGraph V) [DecidableRel T.Adj]
    (parent : V → Option V) (S : Finset V) (level : V → ℕ)
    (hParent : ∀ u v, T.Adj u v → parent u=some v ∨ parent v=some u)
    (hLevel : ∀ u v, u ∉ S → parent u=some v → level u=level v+1)
    (v a : V) (hv : v ∉ S) (ha : parent v=some a) :
    ((T.neighborFinset v).filter (fun w => w ∈ S ∨ level w ≤ level v)) ⊆
      insert a (markedChildren parent S v) := by
  intro w hw
  obtain ⟨hAdj,hEarlier⟩ := mem_filter.mp hw
  rcases hParent v w ((T.mem_neighborFinset v w).mp hAdj) with h | h
  · have hEq : w=a := Option.some.inj (h.symm.trans ha)
    exact mem_insert.mpr (Or.inl hEq)
  · have hS : w ∈ S := by
      by_contra hNot
      have hRank := hLevel w v hNot h
      have hEarlier := hEarlier.resolve_left hNot
      omega
    exact mem_insert_of_mem (mem_filter.mpr ⟨hS,h⟩)

theorem dense_level_at_most_two_earlier (T : SimpleGraph V) [DecidableRel T.Adj]
    (parent : V → Option V) (S : Finset V) (level : V → ℕ)
    (hParent : ∀ u v, T.Adj u v → parent u=some v ∨ parent v=some u)
    (hLevel : ∀ u v, u ∉ S → parent u=some v → level u=level v+1)
    (hClosed : ∀ v ∉ S, (markedChildren parent S v).card ≤ 1)
    (v a : V) (hv : v ∉ S) (ha : parent v=some a) :
    ((T.neighborFinset v).filter (fun w => w ∈ S ∨ level w ≤ level v)).card ≤ 2 := by
  exact (card_le_card (dense_level_earlier_neighbours T parent S level hParent hLevel v a hv ha)).trans
    ((card_insert_le _ _).trans (by have := hClosed v hv; omega))

theorem dense_ordinary_level_only_parent (T : SimpleGraph V) [DecidableRel T.Adj]
    (parent : V → Option V) (S : Finset V) (level : V → ℕ)
    (hParent : ∀ u v, T.Adj u v → parent u=some v ∨ parent v=some u)
    (hLevel : ∀ u v, u ∉ S → parent u=some v → level u=level v+1)
    (v a : V) (hv : v ∉ S) (ha : parent v=some a) (hOrd : markedChildren parent S v=∅) :
    ∀ w, T.Adj v w → (w ∈ S ∨ level w ≤ level v) → w=a := by
  intro w hAdj hBefore
  have h := dense_level_earlier_neighbours T parent S level hParent hLevel v a hv ha
    (mem_filter.mpr ⟨(T.mem_neighborFinset v w).mpr hAdj,hBefore⟩)
  simpa only [hOrd,insert_empty_eq,mem_singleton] using h

end

end HarmoniousTrees.CompactDense
