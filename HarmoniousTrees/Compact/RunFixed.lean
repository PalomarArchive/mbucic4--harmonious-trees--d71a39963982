module

public import HarmoniousTrees.Compact.RunAtlas

@[expose] public section

/-! A nonroot fixed vertex lacks a fixed parent exactly at the
lower split vertex of a long run. -/

namespace HarmoniousTrees.Compact.ParentDepth.RunAtlas

variable {V : Type*} [Fintype V] [DecidableEq V] {Q : ParentDepth V}
  {D H : Finset V} (A : RunAtlas Q D H)

theorem interior_avoids_fixed {v} (hv : v ∈ A.longEnds) {i}
    (hi : i < Q.runLength A.split v) (hPos : 0 < i) :
    Q.ancestor i v ∉ Q.fixedShort A.split := by
  intro h
  rcases Finset.mem_union.mp h with h|h
  · exact Q.run_interior_not_split A.split hi hPos h
  obtain ⟨w,hw,hr⟩ := Finset.mem_biUnion.mp h
  obtain ⟨hu,hLong⟩ := Finset.mem_filter.mp hv
  obtain ⟨ht,hShort⟩ := Finset.mem_filter.mp hw
  have hNe : v ≠ w := by intro he; subst w; omega
  exact Finset.disjoint_left.mp ((Q.run_partition A.split A.closed).2 hu ht hNe)
    (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩) hr

theorem longEnd_fixed {v} (hv : v ∈ A.longEnds) : v ∈ Q.fixedShort A.split :=
  Finset.mem_union_left _ (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2

theorem longEnd_nonroot {v} (hv : v ∈ A.longEnds) : v ≠ Q.root :=
  (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1).1

theorem short_parent {v w} (hv : v ∈ Q.run A.split w) (hw : w ∈ Q.runEnds D H)
    (hShort : Q.runLength A.split w < 54) : Q.parent v ∈ Q.fixedShort A.split := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
  have hi' := Finset.mem_range.mp hi
  rw [← Q.ancestor_succ]
  by_cases h : i+1 = Q.runLength A.split w
  · rw [h]
    exact Finset.mem_union_left _ (Q.run_last_split A.split w)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨w,Finset.mem_filter.mpr ⟨hw,hShort⟩,Finset.mem_image.mpr ⟨i+1,Finset.mem_range.mpr (by omega),rfl⟩⟩)

theorem fixed_boundary (hH : H ⊆ D) (v : V) :
    v ∈ A.longEnds ↔ v ∈ Q.fixedShort A.split ∧ v ≠ Q.root ∧ Q.parent v ∉ Q.fixedShort A.split := by
  constructor
  · intro hv
    have hr := (Finset.mem_filter.mp hv).2
    exact ⟨A.longEnd_fixed hv,A.longEnd_nonroot hv,
      A.interior_avoids_fixed hv (show 1 < Q.runLength A.split v by omega) (by decide)⟩
  · rintro ⟨hv,hne,hp⟩
    rcases Finset.mem_union.mp hv with h|h
    · have hD : v ∈ D := by
        rcases Finset.mem_union.mp h with h|h
        · rcases Finset.mem_union.mp h with h|h
          · exact hH h
          · exact (Finset.mem_filter.mp h).1
        · exact (Finset.mem_filter.mp h).1
      have hEnd : v ∈ Q.runEnds D H := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne,hD⟩,h⟩
      apply Finset.mem_filter.mpr
      refine ⟨hEnd,le_of_not_gt (fun hs => hp (A.short_parent ?_ hEnd hs))⟩
      exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by simp [runLength]),rfl⟩
    · obtain ⟨w,hw,hv⟩ := Finset.mem_biUnion.mp h
      obtain ⟨he,hs⟩ := Finset.mem_filter.mp hw
      exact (hp (A.short_parent hv he hs)).elim

theorem long_covers {x : V} (hx : x ∈ D) (hf : x ∉ Q.fixedShort A.split) :
    ∃ v ∈ A.longEnds, ∃ i, i < Q.runLength A.split v ∧ Q.ancestor i v = x := by
  have hne : x ≠ Q.root := fun he => hf (Finset.mem_union_left _ (he.symm ▸ A.split))
  obtain ⟨w,hw,hs,hr⟩ := Q.run_covers A.split A.closed (Finset.mem_erase.mpr ⟨hne,hx⟩)
  have he : w ∈ Q.runEnds D H := Finset.mem_filter.mpr ⟨hw,hs⟩
  have hl : 54 ≤ Q.runLength A.split w :=
    le_of_not_gt (fun h => hf (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨w,Finset.mem_filter.mpr ⟨he,h⟩,hr⟩)))
  obtain ⟨i,hi,h⟩ := Finset.mem_image.mp hr
  exact ⟨w,Finset.mem_filter.mpr ⟨he,hl⟩,i,Finset.mem_range.mp hi,h⟩

end HarmoniousTrees.Compact.ParentDepth.RunAtlas
