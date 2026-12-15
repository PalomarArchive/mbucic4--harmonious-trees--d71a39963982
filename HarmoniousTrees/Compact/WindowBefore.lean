module

public import HarmoniousTrees.Compact.WindowRepair
public import HarmoniousTrees.Compact.TrunkRestore

@[expose] public section

/-! Match the endpoint repair calculation to the trunk decomposition. -/

namespace HarmoniousTrees.Compact.TrunkPartition

variable {V I J : Type*} [DecidableEq V]
  {D : ParentDepth V} {fixed trunk : Finset V}
  {mark : I → MarkedPath D.parent} {gap : J → TrunkGap D.parent}
  (T : TrunkPartition D fixed trunk mark gap)
  {base P : PartialRows D.parent D.root} {S : FixedRepair.Requests base} {H : ℤ}

include T in
theorem span_fresh (hOld : ∀ v ∈ trunk, v ∈ base.used ↔ v ∈ fixed) :
    ∀ i v, v ∈ (mark i).span → v ∉ base.used :=
  fun i v h hv => Finset.disjoint_left.mp (T.spanFixed i) h ((hOld v (T.spanTrunk i h)).mp hv)

include T in
set_option maxHeartbeats 1200000 in
theorem before (R : ReadyWindows mark S P H)
    (hOld : ∀ v ∈ trunk, v ∈ base.used ↔ v ∈ fixed) (hFixed : fixed ⊆ trunk)
    (hFlags : ∀ v, v ∈ base.temporary ∧ (¬ ∃ A ∈ S.claims, v ∈ A.edges) ↔
      v ∈ fixed ∧ v ≠ D.root ∧ (D.parent v ∉ fixed ∨ D.parent v = D.root))
    (pick : (Fin S.claims.length × Fin 2) ↪ I)
    (hLong : ∀ j, (mark (pick j)).slice = PathSlice.long)
    (hold : Finset I) (hh : ∀ i, i ∈ hold ↔ i ∉ Set.range pick)
    (ambient : Finset V) (hUse : ∀ v ∈ base.used, v ∈ ambient) (hTrunk : trunk ⊆ ambient)
    (hA : ∀ A ∈ S.claims, |A.output| ≤ H ∧ |A.input| ≤ H) :
    ∃ Q : PartialRows D.parent D.root, RoundPiece.Keeps P Q ∧ Q.Balanced 0 ∧
      (∀ v ∈ Q.used, v ∈ ambient) ∧ BeforeGaps D fixed trunk mark hold Q ∧
      ∀ a ∈ Q.rows.map Prod.snd, |a| ≤ max H (windowRepairCost ambient.card S.reserve.card H) := by
  have hf := T.span_fresh hOld
  obtain ⟨Q,hKeep,hB,hU,hT,hBound⟩ := R.repair pick hLong T.windows hf ambient hUse
    (fun i => (T.spanTrunk i).trans hTrunk) hA
  have hNew (i) (v) (hv : v ∈ (mark i).span) : ¬ ∃ A ∈ S.claims, v ∈ A.edges := by
    rintro ⟨A,_,ha⟩
    exact hf i v hv (base.temporary_used _ (A.virtual ha)).1
  refine ⟨Q,hKeep,hB,?_,⟨?_,?_,?_,?_,?_⟩,hBound⟩
  · intro v hv
    rw [hU,R.used] at hv
    rcases hv with (h|⟨i,hi⟩)|⟨i,hi⟩
    · exact hUse v h
    · exact hTrunk (T.spanTrunk i (Finset.mem_union_left _ hi))
    · exact hTrunk (T.spanTrunk _ ((mark _).inside_subset hi))
  · intro v hv
    exact (hKeep _ ((R.used v).mpr (.inl ((hOld v (hFixed hv)).mpr hv)))).1
  · exact fun i v hv => (hKeep _ (R.endpoint i hv).1).1
  · intro i v hv
    rw [hU,or_iff_right (R.inside_fresh T.windows hf i hv),hh,not_not]
    constructor
    · rintro ⟨j,hj⟩
      refine ⟨j,?_⟩
      by_contra hn
      exact Finset.disjoint_left.mp (MarkedPath.cross T.windows hn)
        ((mark _).inside_subset hj) ((mark _).inside_subset hv)
    · rintro ⟨j,rfl⟩
      exact ⟨j,hv⟩
  · intro v hv hu
    rw [hU,R.used] at hu
    rcases hu with (h|⟨i,hi⟩)|⟨i,hi⟩
    · exact .inl ((hOld _ hv).mp h)
    · exact .inr ⟨i,Finset.mem_union_left _ hi⟩
    · exact .inr ⟨_,(mark _).inside_subset hi⟩
  · intro v
    rw [hT,R.temp]
    constructor
    · rintro ⟨h|⟨i,hi⟩,ha,hn⟩
      · exact .inl ((hFlags v).mp ⟨h,ha⟩)
      · rcases Finset.mem_insert.mp hi with h|h
        · exact .inr (.inl ⟨i,h.symm⟩)
        · have e := (Finset.mem_singleton.mp h).symm
          refine .inr (.inr ⟨i,(hh _).mpr ?_,e⟩)
          rintro ⟨j,rfl⟩
          exact hn ⟨j,e⟩
    · rintro (ho|⟨i,rfl⟩|⟨i,hi,rfl⟩)
      · obtain ⟨ht,ha⟩ := (hFlags _).mpr ho
        refine ⟨.inl ht,ha,?_⟩
        rintro ⟨j,rfl⟩
        exact Finset.disjoint_left.mp (T.spanFixed _) (mark _).lower_mem ho.1
      · exact ⟨.inr ⟨i,by simp [MarkedPath.endpoints]⟩,hNew _ _ (mark i).upper_mem,
          fun ⟨j,hj⟩ => MarkedPath.upper_ne_any_lower T.windows i (pick j) hj.symm⟩
      · exact ⟨.inr ⟨i,by simp [MarkedPath.endpoints]⟩,hNew _ _ (mark i).lower_mem,
          fun ⟨j,hj⟩ => (hh i).mp hi ⟨j,MarkedPath.lower_injective T.windows hj⟩⟩

end HarmoniousTrees.Compact.TrunkPartition
