module

public import HarmoniousTrees.Compact.TripleExecute

@[expose] public section

/-! Report the last layer on the original graph, separating unassigned
vertices and the boundary edges held for the final place. -/

namespace HarmoniousTrees.Compact

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

structure RowPhase (start P : PartialRows parent root) (ambient target saved restore : Finset V)
    (scale H : ℤ) : Prop where
  kept : ∀ v ∈ start.used, v ∈ P.used ∧ P.value v = scale*start.value v
  domain : ∀ v ∈ P.used, v ∈ ambient
  covers : ∀ v ∈ target, v ∉ saved → v ∈ P.used
  untouched : ∀ v ∈ saved, v ∉ P.used
  temporary : P.temporary = restore
  balanced : P.Balanced 0
  bound : ∀ a ∈ P.rows.map Prod.snd, |a| ≤ H

namespace TripleSchedule

variable {levels batches : ℕ} {base : PartialRows parent root}
  {t : Fin levels × Fin batches → OrdinaryTriple V} {ambient : Finset V}
  {K M : ℕ} {A B c : ℤ} (S : TripleSchedule base t ambient K M A B c)

include S in
theorem finish (hc : 0 < c) (hAB : 0 ≤ A*B) (hMoves : B ≠ -A)
    (hUse : ∀ v ∈ base.used, v ∈ ambient) (hOld : base.Balanced 0)
    (H : ℤ) (hH : 0 ≤ H) (hB : ∀ a ∈ base.rows.map Prod.snd, |a| ≤ H)
    (target saved restore : Finset V)
    (hCover : ∀ v ∈ target, v ∉ saved → v ∈ base.used ∨ ∃ i, v ∈ (t i).stage.required)
    (hAway : ∀ v ∈ saved, v ∉ base.used ∧ ∀ i, v ∉ (t i).stage.footprint)
    (hRestore : ∀ v, v ∈ restore ↔ v ∈ base.temporary ∧ ¬ ∃ i, v ∈ (t i).stage.restore) :
    ∃ P : PartialRows parent root, RowPhase base P ambient target saved restore (c^levels)
      (layerHeight ambient.card K M A B c H levels) := by
  obtain ⟨P,h⟩ := S.execute hc hAB hMoves hUse hOld H hH hB
  refine ⟨P,h.kept,?_,?_,?_,?_,h.balanced,h.bound⟩
  · intro v hv
    rcases h.used _ hv with hv|⟨i,_,hi⟩
    · exact hUse _ hv
    · exact S.domain i hi
  · intro v hv hs
    rcases hCover _ hv hs with hv|⟨i,hi⟩
    · exact (h.kept _ hv).1
    · exact h.assigned i i.1.isLt v hi
  · intro v hv hu
    rcases h.used _ hu with hb|⟨i,_,hi⟩
    · exact (hAway v hv).1 hb
    · exact (hAway v hv).2 i hi
  · ext v
    rw [h.temporary,hRestore]
    simp

end TripleSchedule
end HarmoniousTrees.Compact
