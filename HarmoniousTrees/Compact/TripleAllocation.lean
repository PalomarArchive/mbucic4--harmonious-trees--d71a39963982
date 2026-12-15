module

public import HarmoniousTrees.Compact.TripleFormation
public import HarmoniousTrees.Compact.TripleFinish

@[expose] public section

/-! Complete the ordinary levels given the disjoint closing assignments
and the forest of remaining vertices with parent order. -/

namespace HarmoniousTrees.Compact.ClosingFields

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base : PartialRows parent root} {target ambient U : Finset V}
  {K M levels batches : ℕ} {A B c : ℤ}
  (F : ClosingFields (Fin levels × Fin batches) base target U K)
  (X : ExposedPacking parent base.used.toFinset U levels batches M)
  (L : TripleSupplies (Fin levels × Fin batches) base target ambient K A B c)

theorem schedule (hUse : ∀ v ∈ base.used, v ∈ target) (hAmbient : target ⊆ ambient) :
    TripleSchedule base (F.task X L) ambient K M A B c := by
  refine ⟨F.task_prepared X L,L.plan,?_,F.independent X L,?_,?_,L.positive,L.negative⟩
  · intro j
    exact Finset.union_subset ((F.sub_target X L j).trans hAmbient)
      ((F.optional_outside X L j).trans Finset.sdiff_subset)
  · intro j
    constructor
    · intro v hv
      rcases Finset.mem_union.mp hv with h|h
      · rcases (F.required_iff X L j v).mp h with h|⟨i,h⟩
        · exact F.free v (X.domain j h)
        · exact F.fresh _ v h
      · exact fun hu => (Finset.mem_sdiff.mp (L.subset j h)).2 (hUse v hu)
    · intro v hv
      obtain ⟨i,hi⟩ := (F.restore_iff X L j v).mp hv
      exact F.temporary _ hi
  · intro j v hv
    rcases X.before j v (Finset.mem_toList.mp hv) with h|⟨i,hi,h⟩
    · exact Or.inl (List.mem_toFinset.mp h)
    · exact Or.inr ⟨i,hi,(F.required_iff X L i _).mpr (.inl h)⟩

include F X L in
theorem finish (hUse : ∀ v ∈ base.used, v ∈ target) (hAmbient : target ⊆ ambient)
    (hc : 0 < c) (hAB : 0 ≤ A*B) (hMoves : B ≠ -A)
    (hOld : base.Balanced 0) (H : ℤ) (hH : 0 ≤ H)
    (hB : ∀ a ∈ base.rows.map Prod.snd, |a| ≤ H)
    (saved boundary : Finset V) (hSaved : saved ⊆ target)
    (hCover : ∀ v ∈ target, v ∉ saved → v ∈ base.used ∨ v ∈ U ∨ ∃ i, v ∈ F.keys i)
    (hAway : ∀ v ∈ saved, v ∉ base.used ∧ v ∉ U ∧ ∀ i, v ∉ F.keys i)
    (hRestore : ∀ v, v ∈ boundary ↔ v ∈ base.temporary ∧ ¬ ∃ i, v ∈ F.restore i) :
    ∃ P : PartialRows parent root, RowPhase base P ambient target saved boundary (c^levels)
      (layerHeight ambient.card K M A B c H levels) := by
  apply (F.schedule X L hUse hAmbient).finish hc hAB hMoves (fun v hv => hAmbient (hUse _ hv))
    hOld H hH hB target saved boundary
  · intro v hv hs
    rcases hCover v hv hs with h|h|⟨⟨j,i⟩,hi⟩
    · exact Or.inl h
    · obtain ⟨j,hj⟩ := X.complete _ h
      exact Or.inr ⟨j,(F.required_iff X L _ _).mpr (.inl hj)⟩
    · exact Or.inr ⟨j,(F.required_iff X L _ _).mpr (.inr ⟨i,hi⟩)⟩
  · intro v hv
    obtain ⟨hb,hu,hk⟩ := hAway _ hv
    refine ⟨hb,?_⟩
    intro j hj
    rcases Finset.mem_union.mp hj with h|h
    · rcases (F.required_iff X L j v).mp h with h|⟨i,h⟩
      · exact hu (X.domain j h)
      · exact hk _ h
    · exact (Finset.mem_sdiff.mp (L.subset j h)).2 (hSaved hv)
  · intro v
    rw [hRestore]
    simp only [F.restore_iff X L,Prod.exists]

end HarmoniousTrees.Compact.ClosingFields
