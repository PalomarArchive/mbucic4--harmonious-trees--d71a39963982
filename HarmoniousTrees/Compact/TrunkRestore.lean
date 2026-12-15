module

public import HarmoniousTrees.Compact.MarkedPaths
public import HarmoniousTrees.Compact.WindowFlags

@[expose] public section

/-! After repairing the fixed edges, fill all unmarked trunk gaps. Only
the held subpaths may now have temporary lower endpoints. -/

namespace HarmoniousTrees.Compact

variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [Fintype J]
  {D : ParentDepth V} {fixed trunk : Finset V}
  {mark : I → MarkedPath D.parent} {gap : J → TrunkGap D.parent}

structure BeforeGaps (D : ParentDepth V) (fixed trunk : Finset V)
    (mark : I → MarkedPath D.parent) (hold : Finset I) (P : PartialRows D.parent D.root) : Prop where
  old : ∀ v ∈ fixed, v ∈ P.used
  ends : ∀ i v, v ∈ (mark i).endpoints → v ∈ P.used
  inner : ∀ i v, v ∈ (mark i).inside → (v ∈ P.used ↔ i ∉ hold)
  only : ∀ v ∈ trunk, v ∈ P.used → v ∈ fixed ∨ ∃ i, v ∈ (mark i).span
  flags : ∀ v, v ∈ P.temporary ↔
    (v ∈ fixed ∧ v ≠ D.root ∧ (D.parent v ∉ fixed ∨ D.parent v = D.root)) ∨
    (∃ i, (mark i).upper = v) ∨ ∃ i ∈ hold, (mark i).lower = v

namespace TrunkPartition

variable (T : TrunkPartition D fixed trunk mark gap)

include T in
theorem span_disjoint : Pairwise (fun i j => Disjoint (mark i).span (mark j).span) :=
  fun {_ _} h => Disjoint.mono (MarkedPath.span_subset _) (MarkedPath.span_subset _) (T.windows h)

include T in
theorem lower_not_gap {i j} : (mark i).lower ≠ (gap j).bottom := by
  intro he
  rcases (T.bottom _).mp ⟨j,he.symm⟩ with h|⟨k,hk⟩
  · exact Finset.disjoint_left.mp (T.spanFixed i) (mark i).lower_mem h.1
  · by_cases h : k = i
    · subst k; exact (mark i).upper_ne_lower hk
    · exact Finset.disjoint_left.mp (T.span_disjoint h) (mark k).upper_mem (hk.symm ▸ (mark i).lower_mem)

include T in
set_option maxHeartbeats 700000 in
theorem restore (hold : Finset I) (P : PartialRows D.parent D.root)
    (h : BeforeGaps D fixed trunk mark hold P) (hBal : P.Balanced 0)
    (ambient : Finset V) (hUse : ∀ v ∈ P.used, v ∈ ambient) (hTrunk : trunk ⊆ ambient)
    (H : ℤ) (hH : 0 ≤ H) (hBound : ∀ a ∈ P.rows.map Prod.snd, |a| ≤ H) :
    ∃ R : PartialRows D.parent D.root, RoundPiece.Keeps P R ∧ R.Balanced 0 ∧
      (∀ v ∈ R.used, v ∈ ambient) ∧
      (∀ v ∈ trunk, v ∈ R.used ∨ ∃ i ∈ hold, v ∈ (mark i).inside) ∧
      (∀ i ∈ hold, ∀ v ∈ (mark i).inside, v ∉ R.used) ∧
      R.temporary = hold.image (fun i => (mark i).lower) ∧
      ∀ a ∈ R.rows.map Prod.snd, |a| ≤ TrunkGap.height ambient.card H := by
  have hTop (j) : (gap j).top ∈ P.used := by
    rcases T.top j with hv|⟨i,he⟩
    · exact h.old _ hv
    · exact h.ends i _ (by rw [← he]; simp [MarkedPath.endpoints])
  have hBottom (j) : (gap j).bottom ∈ P.temporary := by
    rw [h.flags]
    rcases (T.bottom _).mp ⟨j,rfl⟩ with ⟨hv,hn,hp⟩|hu
    · exact .inl ⟨hv,hn,.inl hp⟩
    · exact .inr (.inl hu)
  have hFresh (j) (v) (hv : v ∈ (gap j).middle) : v ∉ P.used := by
    obtain ⟨ht,hf,hm⟩ := T.middle j v hv
    intro hu
    rcases h.only v ht hu with hf'|⟨i,hi⟩
    · exact hf hf'
    · exact hm i hi
  obtain ⟨Q,hKept,hB,hKeys,hTmp,hQ⟩ := TrunkGap.run gap T.gapDisjoint T.unique P hBal
    ambient hUse hTop hBottom (fun j v hv => hTrunk (T.middle j v (List.mem_toFinset.mp hv)).1)
    hFresh H hH hBound
  let flags := hold.image (fun i => (mark i).lower)
  have hs : flags ⊆ Q.temporary := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    refine (hTmp _).mpr ⟨(h.flags _).mpr (.inr (.inr ⟨i,hi,rfl⟩)),?_⟩
    rintro ⟨j,he⟩
    exact T.lower_not_gap he.symm
  have hr (v) (hv : v ∈ Q.temporary) (hn : v ∉ flags) : D.parent v = D.root := by
    obtain ⟨ht,hg⟩ := (hTmp v).mp hv
    rw [T.bottom] at hg
    rcases (h.flags v).mp ht with ⟨hf,hv,hp|hp⟩|hu|hl
    · exact (hg (.inl ⟨hf,hv,hp⟩)).elim
    · exact hp
    · exact (hg (.inr hu)).elim
    · exact (hn (Finset.mem_image.mpr hl)).elim
  refine ⟨Q.keepFlags flags hs hr,hKept,Q.keepFlags_balance flags hs hr hB,?_,?_,?_,rfl,hQ⟩
  · intro v hv
    rcases (hKeys _).mp hv with h'|⟨j,hj⟩
    · exact hUse _ h'
    · exact hTrunk (T.middle j v hj).1
  · intro v hv
    rcases T.cover _ hv with h'|⟨i,hi⟩|⟨j,hj⟩
    · exact Or.inl (hKept v (h.old _ h')).1
    · rcases Finset.mem_union.mp hi with he|he
      · exact Or.inl (hKept v (h.ends i v he)).1
      by_cases hh : i ∈ hold
      · exact Or.inr ⟨i,hh,he⟩
      · exact Or.inl (hKept v ((h.inner i v he).mpr hh)).1
    · exact Or.inl ((hKeys v).mpr (.inr ⟨j,hj⟩))
  · intro i hi v hv hu
    rcases (hKeys _).mp hu with he|⟨j,hj⟩
    · exact (h.inner i v hv).mp he hi
    · exact (T.middle j v hj).2.2 i ((mark i).inside_subset hv)

end TrunkPartition
end HarmoniousTrees.Compact
