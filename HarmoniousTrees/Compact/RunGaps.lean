module

public import HarmoniousTrees.Compact.RunFixed
public import HarmoniousTrees.Compact.GapJobs

@[expose] public section

/-! Enumerate the long gaps on all split runs and locate their ends. -/

namespace HarmoniousTrees.Compact.ParentDepth.RunAtlas

variable {V : Type*} [Fintype V] [DecidableEq V] {Q : ParentDepth V}
  {D H : Finset V} (A : RunAtlas Q D H)

abbrev GapIndex := Σ v : A.longEnds, (A.windows v).lower

noncomputable def gap (j : A.GapIndex) : TrunkGap Q.parent where
  top := Q.ancestor ((A.windows j.1).next j.2) j.1.val
  bottom := Q.ancestor j.2.val j.1.val
  middle := Q.gapMiddle j.1.val j.2.val ((A.windows j.1).next j.2)
  chain := Q.gapMiddle_chain ((A.windows j.1).next_mem j.2).2
  nodup := Q.gapMiddle_nodup (((A.windows j.1).next_bounds j.2).2.trans (A.end_depth j.1.property))
  long := by
    rw [gapMiddle_length]
    have := ((A.windows j.1).next_bounds j.2).1
    omega

theorem gap_bottom_injective : Function.Injective (fun i => (A.gap i).bottom) := by
  rintro ⟨v,l⟩ ⟨w,m⟩ he
  have hv := (A.windows v).lower_bound l.property
  have hw := (A.windows w).lower_bound m.property
  obtain ⟨h,h'⟩ := A.run_unique v.property w.property
    (show l.val < Q.runLength A.split v by omega) (show m.val < Q.runLength A.split w by omega) he
  have heq : v = w := Subtype.ext h
  subst w
  exact congrArg (fun i => Sigma.mk v i : (A.windows v).lower → A.GapIndex) (Subtype.ext h')

theorem gap_disjoint : Pairwise (fun i j => Disjoint (A.gap i).middle.toFinset (A.gap j).middle.toFinset) := by
  rintro ⟨v,l⟩ ⟨w,m⟩ hne
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,hi',he⟩ := Q.gapMiddle_mem.mp (List.mem_toFinset.mp hx)
  obtain ⟨j,hj,hj',he'⟩ := Q.gapMiddle_mem.mp (List.mem_toFinset.mp hy)
  change l.val < i at hi
  change i < (A.windows v).next l at hi'
  change m.val < j at hj
  change j < (A.windows w).next m at hj'
  obtain ⟨h,hij⟩ := A.run_unique v.property w.property
    (hi'.trans_le ((A.windows v).next_bounds l).2)
    (hj'.trans_le ((A.windows w).next_bounds m).2) (he.trans he'.symm)
  have heq : v = w := Subtype.ext h
  subst w
  rcases lt_trichotomy l.val m.val with h|h|h
  · have := (A.windows v).ordered h
    omega
  · have h' : l = m := Subtype.ext h
    subst m
    exact hne rfl
  · have := (A.windows v).ordered h
    omega

theorem gap_top (i : A.GapIndex) : (A.gap i).top ∈ Q.fixedShort A.split ∨
    ∃ s ∈ A.selected, A.lower s = (A.gap i).top := by
  change Q.ancestor ((A.windows i.1).next i.2) i.1.val ∈ _ ∨ _
  rcases (A.windows i.1).mem_upper.mp ((A.windows i.1).next_mem i.2).1 with he|⟨e,he,hu⟩
  · rw [he]
    exact Or.inl (Finset.mem_union_left _ (Q.run_last_split A.split _))
  obtain ⟨s,hs,hv,rfl⟩ := A.cut_iff.mp he
  exact Or.inr ⟨s,hs,congrArg₂ Q.ancestor hu hv⟩

theorem gap_bottom_iff (x : V) : (∃ i, (A.gap i).bottom = x) ↔
    x ∈ A.longEnds ∨ ∃ s ∈ A.selected, A.upper s = x := by
  constructor
  · rintro ⟨⟨v,l⟩,rfl⟩
    change Q.ancestor l.val v.val ∈ _ ∨ ∃ s ∈ A.selected, A.upper s = Q.ancestor l.val v.val
    rcases (A.windows v).mem_lower.mp l.property with hl|⟨e,he,hu⟩
    · rw [hl]
      exact Or.inl v.property
    · obtain ⟨s,hs,hv,rfl⟩ := A.cut_iff.mp he
      exact Or.inr ⟨s,hs,congrArg₂ Q.ancestor hu hv⟩
  · rintro (h|⟨s,hs,rfl⟩)
    · let v : A.longEnds := ⟨x,h⟩
      exact ⟨⟨v,⟨0,(A.windows v).mem_lower.mpr (.inl rfl)⟩⟩,rfl⟩
    · let v : A.longEnds := ⟨s.1,A.selected_end hs⟩
      have he : A.interval s ∈ (A.windows v).cuts := A.cut_iff.mpr ⟨s,hs,rfl,rfl⟩
      exact ⟨⟨v,⟨(A.interval s).2,(A.windows v).mem_lower.mpr (.inr ⟨_,he,rfl⟩)⟩⟩,rfl⟩

end HarmoniousTrees.Compact.ParentDepth.RunAtlas
