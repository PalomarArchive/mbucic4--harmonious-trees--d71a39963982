module

public import HarmoniousTrees.Compact.RunGaps

@[expose] public section

/-! Every trunk vertex lies in the fixed part, one of the marked
subpaths, or the interior of one of the long gaps. -/

namespace HarmoniousTrees.Compact.ParentDepth.RunAtlas

variable {V : Type*} [Fintype V] [DecidableEq V] {Q : ParentDepth V}
  {D H : Finset V} (A : RunAtlas Q D H)

def marked (s : V × ℕ) := insert (A.upper s) (insert (A.lower s) (A.inside s))

theorem marked_iff {s : V × ℕ} {x : V} :
    x ∈ A.marked s ↔ ∃ i ∈ Finset.Icc (A.interval s).1 (A.interval s).2, Q.ancestor i s.1 = x := by
  have h := (A.slice s).bounds s.2
  change placeStart s.2 ≤ (A.interval s).1 ∧ (A.interval s).1 < (A.interval s).2 ∧ _ at h
  simp only [marked,Finset.mem_insert,upper,lower,inside,Finset.mem_image,Finset.mem_Ioo,Finset.mem_Icc]
  constructor
  · rintro (rfl|rfl|⟨i,hi,he⟩)
    · exact ⟨_,⟨h.2.1.le,le_rfl⟩,rfl⟩
    · exact ⟨_,⟨le_rfl,h.2.1.le⟩,rfl⟩
    · exact ⟨i,⟨hi.1.le,hi.2.le⟩,he⟩
  · rintro ⟨i,hi,rfl⟩
    rcases hi.2.eq_or_lt with he|he
    · exact Or.inl (congrArg (fun j => Q.ancestor j s.1) he)
    rcases hi.1.eq_or_lt with hl|hl
    · exact Or.inr (Or.inl (congrArg (fun j => Q.ancestor j s.1) hl.symm))
    exact Or.inr (Or.inr ⟨i,⟨hl,he⟩,rfl⟩)

theorem marked_subset (s) : A.marked s ⊆ Q.placeVertices s := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := A.marked_iff.mp hx
  have hi' := Finset.mem_Icc.mp hi
  have hh := (A.slice s).bounds s.2
  change placeStart s.2 ≤ (A.interval s).1 ∧ _ ∧ (A.interval s).2 ≤ placeEnd s.2 at hh
  exact Finset.mem_image.mpr ⟨i,Finset.mem_Icc.mpr ⟨hh.1.trans hi'.1,hi'.2.trans hh.2.2⟩,rfl⟩

theorem gap_inside (j : A.GapIndex) {x} (h : x ∈ (A.gap j).middle) :
    x ∈ D ∧ x ∉ Q.fixedShort A.split ∧ ∀ s ∈ A.selected, x ∉ A.marked s := by
  obtain ⟨i,hi,hi',rfl⟩ := Q.gapMiddle_mem.mp h
  have hLess := hi'.trans_le ((A.windows j.1).next_bounds j.2).2
  have hEnd := j.1.property
  have hD := Q.run_subset A.split A.closed
    (Finset.mem_filter.mp (Finset.mem_filter.mp hEnd).1).1
  refine ⟨Finset.mem_of_mem_erase (hD (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hLess,rfl⟩)),
    A.interior_avoids_fixed hEnd hLess (Nat.zero_lt_of_lt hi),?_⟩
  intro s hs he
  obtain ⟨m,hm,hEq⟩ := A.marked_iff.mp he
  have hUp := (Finset.mem_Icc.mp hm).2
  have hb := (A.selected_bounds hs).2.2
  have hlt : m < Q.runLength A.split s.1 := by omega
  obtain ⟨hv,rfl⟩ := A.run_unique (A.selected_end hs) hEnd hlt hLess hEq
  exact (A.windows j.1).gap_avoids j.2 hi hi' (A.interval s) (A.cut_iff.mpr ⟨s,hs,hv,rfl⟩) hm

theorem covers {x : V} (hx : x ∈ D) :
    x ∈ Q.fixedShort A.split ∨ (∃ s ∈ A.selected, x ∈ A.marked s) ∨ ∃ j, x ∈ (A.gap j).middle := by
  by_cases hf : x ∈ Q.fixedShort A.split
  · exact Or.inl hf
  obtain ⟨v,hv,i,hi,rfl⟩ := A.long_covers hx hf
  let w : A.longEnds := ⟨v,hv⟩
  rcases (A.windows w).covers hi with ⟨e,he,hin⟩|⟨l,hl,hu⟩
  · obtain ⟨s,hs,hv',rfl⟩ := A.cut_iff.mp he
    exact Or.inr (Or.inl ⟨s,hs,A.marked_iff.mpr ⟨i,hin,congrArg (Q.ancestor i) hv'⟩⟩)
  rcases hl.eq_or_lt with h|h
  · have he : ∃ j, (A.gap j).bottom = Q.ancestor i v :=
      ⟨⟨w,l⟩,congrArg (fun m => Q.ancestor m v) h⟩
    rcases (A.gap_bottom_iff _).mp he with hEnd|⟨s,hs,he'⟩
    · exact Or.inl (A.longEnd_fixed hEnd)
    · exact Or.inr (Or.inl ⟨s,hs,Finset.mem_insert.mpr (Or.inl he'.symm)⟩)
  · exact Or.inr (Or.inr ⟨⟨w,l⟩,Q.gapMiddle_mem.mpr ⟨i,h,hu,rfl⟩⟩)

end HarmoniousTrees.Compact.ParentDepth.RunAtlas
