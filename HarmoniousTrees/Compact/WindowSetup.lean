module

public import HarmoniousTrees.Compact.WindowRepairTask
public import HarmoniousTrees.Compact.EndpointJobs

@[expose] public section

/-! Prepare window endpoints jointly where required, protecting the
fixed-edge repair sites until their claims are installed. -/

namespace HarmoniousTrees.Compact

variable {V I : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base : PartialRows parent root}

structure ReadyWindows (mark : I → MarkedPath parent) (S : FixedRepair.Requests base)
    (P : PartialRows parent root) (H : ℤ) : Prop where
  keeps : RoundPiece.Keeps base P
  balanced : P.Balanced 0
  used : ∀ v, v ∈ P.used ↔ v ∈ base.used ∨ ∃ i, v ∈ (mark i).endpoints
  temp : ∀ v, v ∈ P.temporary ↔ v ∈ base.temporary ∨ ∃ i, v ∈ (mark i).endpoints
  protect : ∀ a ∈ P.rows.map Prod.snd, a ∈ base.rows.map Prod.snd ∨ a ∉ S.reserve
  bound : ∀ a ∈ P.rows.map Prod.snd, |a| ≤ H

theorem prepare_windows (mark : I → MarkedPath parent) (S : FixedRepair.Requests base)
    (jobs : List (SetupJob parent root)) (ambient : Finset V) (H : ℤ)
    (hB : base.Balanced 0) (hOld : ∀ a ∈ base.rows.map Prod.snd, |a| ≤ H)
    (hUse : ∀ v ∈ base.used, v ∈ ambient)
    (hInside : ∀ i, (mark i).span ⊆ ambient)
    (hDis : jobs.Pairwise (fun A B => Disjoint A.keys B.guard))
    (hKeys : ∀ v, (∃ job ∈ jobs, v ∈ job.keys) ↔ ∃ i, v ∈ (mark i).endpoints)
    (hTemp : ∀ job ∈ jobs, job.temporary = job.keys)
    (hFresh : ∀ job ∈ jobs, ∀ v ∈ job.guard, v ∉ base.used)
    (hInstall : ∀ job ∈ jobs, job.Installable base ambient S.reserve H) :
    ∃ P : PartialRows parent root, ReadyWindows mark S P H ∧ ∀ job ∈ jobs, job.predicate P := by
  obtain ⟨Q,hQ⟩ := SetupJob.exists_setup_schedule jobs hDis base base (RoundPiece.Keeps.refl _)
    ambient S.reserve H hUse (by
      intro job hj v hv
      obtain ⟨i,hi⟩ := (hKeys _).mp ⟨job,hj,hv⟩
      exact hInside i (Finset.mem_union_left _ hi)) hFresh hInstall
  refine ⟨Q.apply,⟨(RoundPiece.Keeps.refl _).extend Q,hQ.balanced.balance hB (by rfl),?_,?_,?_,?_⟩,
    fun _ hj => SetupJob.glue_predicate hQ.prepared hj⟩
  · intro v
    rw [hQ.used_iff,SetupJob.glue_keys_iff,hKeys]
  · intro v
    rw [hQ.temporary_iff,SetupJob.glue_temporary_iff,← hKeys]
    apply or_congr_right
    exact exists_congr fun j => and_congr_right fun hj => by rw [hTemp j hj]
  · intro a ha
    rw [Q.values_append,List.mem_append] at ha
    exact ha.imp id (fun h => (hQ.bounds a h).1)
  · intro a ha
    rw [Q.values_append,List.mem_append] at ha
    exact ha.elim (hOld a) (fun h => (hQ.bounds a h).2)

namespace ReadyWindows

variable {mark : I → MarkedPath parent} {S : FixedRepair.Requests base}
  {P : PartialRows parent root} {H : ℤ} (R : ReadyWindows mark S P H)

include R in
theorem temps : base.temporary ⊆ P.temporary := fun v hv => (R.temp v).mpr (.inl hv)

include R in
theorem endpoint (i : I) {v} (hv : v ∈ (mark i).endpoints) :
    v ∈ P.used ∧ v ∈ P.temporary :=
  ⟨(R.used v).mpr (.inr ⟨i,hv⟩),(R.temp v).mpr (.inr ⟨i,hv⟩)⟩

include R in
theorem inside_fresh
    (hDis : Pairwise (fun i j => Disjoint (mark i).path.windowSites (mark j).path.windowSites))
    (hFresh : ∀ i v, v ∈ (mark i).span → v ∉ base.used)
    (i : I) {v} (hv : v ∈ (mark i).inside) : v ∉ P.used := by
  intro h
  rcases (R.used v).mp h with h|⟨j,hj⟩
  · exact hFresh _ _ ((mark i).inside_subset hv) h
  by_cases he : i = j
  · subst j; exact Finset.disjoint_left.mp (mark i).inside_away hv hj
  exact Finset.disjoint_left.mp (hDis he) ((mark i).span_subset ((mark i).inside_subset hv))
    ((mark j).span_subset (Finset.mem_union_left _ hj))

end ReadyWindows

end HarmoniousTrees.Compact
