module

public import HarmoniousTrees.Compact.LocalWindow

@[expose] public section

/-! The side interval starts with a vertex of negative slope. Its
children are exactly the positive seeds of the remaining forest. -/

namespace HarmoniousTrees.Compact.SidePaths.Place

variable {V : Type*} [DecidableEq V] [Fintype V] {D : ParentDepth V} {c : ℕ}
  (R : PartialRows D.parent D.root) (P : Place D.parent c)
  (hUp : ∀ i, P.upper i ∈ R.used)
  (hFree : ∀ i, P.first i ∉ R.used)
  (hOnto : ∀ v, (∃ i, D.parent v = P.first i) → v ∈ P.seedKeys)

theorem seed_parent {v} (hv : v ∈ P.seedKeys) : ∃ i, D.parent v = P.first i := by
  obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp hv
  exact ⟨i,P.children_parent i j j.isLt⟩

include hUp hFree in
theorem first_outside (i) : P.first i ∉ D.heldRegion R.used.toFinset P.seedKeys.toFinset := by
  intro hv
  rcases D.held_parent_or_start hv with h|h
  · obtain ⟨j,hj⟩ := P.seed_parent (List.mem_toFinset.mp h)
    rw [P.first_parent] at hj
    exact hFree j (hj ▸ hUp i)
  · rw [P.first_parent] at h
    exact D.held_avoids_fixed h (List.mem_toFinset.mpr (hUp i))

include hUp in
theorem no_seed_below_child {v} (hv : D.parent (D.parent v) ∉ R.used) : v ∉ P.seedKeys := by
  intro h
  obtain ⟨i,hi⟩ := P.seed_parent h
  rw [hi,P.first_parent] at hv
  exact hv (hUp i)

include hFree hOnto in
theorem side_region (hSeed : ∀ v ∈ P.seedKeys, v ∉ R.used) (starts : Finset V) (hFirst : ∀ i, P.first i ∈ starts)
    (hStarts : ∀ v ∈ starts, (∃ i, P.first i = v) ∨ v ∈ P.seedKeys)
    (v : V) : v ∈ D.heldSet R.used.toFinset starts ↔ (∃ i, P.first i = v) ∨
      v ∈ D.heldRegion R.used.toFinset P.seedKeys.toFinset := by
  let fixed := R.used.toFinset
  have hd (w) (hw : w ∉ fixed) : 0 < D.depth w :=
    Nat.pos_of_ne_zero fun h => hw (List.mem_toFinset.mpr ((D.eq_root _ h).symm ▸ R.root_used))
  have hf (i) : P.first i ∈ D.heldRegion fixed starts :=
    D.held_not_fixed_start (hFirst i) (fun h => hFree i (List.mem_toFinset.mp h))
  rw [ParentDepth.mem_heldSet]
  constructor
  · intro hv
    refine D.heldRegion_subset (region := {w | (∃ i, P.first i = w) ∨
        w ∈ D.heldRegion fixed P.seedKeys.toFinset}) (fixed := fixed)
        (starts := starts) ?_ ?_ hv
    · intro w hw
      rcases hStarts w hw with hs|hs
      · exact Or.inl hs
      · exact Or.inr (D.held_not_fixed_start (List.mem_toFinset.mpr hs)
          (fun h => hSeed _ hs (List.mem_toFinset.mp h)))
    · intro w hpos hnf hp
      refine Or.inr ?_
      rcases hp with ⟨i,hi⟩|hp
      · exact D.held_not_fixed_start (List.mem_toFinset.mpr (hOnto _ ⟨i,hi.symm⟩)) hnf
      · exact D.parent_held_of_not_fixed hnf hpos hp
  · rintro (⟨i,rfl⟩|hv)
    · exact hf i
    · exact D.heldRegion_subset (region := D.heldRegion fixed starts)
        (fixed := fixed) (starts := P.seedKeys.toFinset) (by
          intro w hw
          obtain ⟨i,hi⟩ := P.seed_parent (List.mem_toFinset.mp hw)
          have hn : w ∉ fixed := fun h => hSeed _ (List.mem_toFinset.mp hw) (List.mem_toFinset.mp h)
          exact D.parent_held_of_not_fixed hn (hd w hn) (hi.symm ▸ hf i))
        (fun _ hd hn hp => D.parent_held_of_not_fixed hn hd hp) hv

end HarmoniousTrees.Compact.SidePaths.Place
