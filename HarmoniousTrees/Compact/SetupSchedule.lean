module

public import HarmoniousTrees.Compact.RoundPieces

@[expose] public section

/-! Prepare all selected graph places before repairs and closing rounds.
Their numeric data persist as unrelated rows are added. -/

namespace HarmoniousTrees.Compact

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

structure SetupJob (parent : V → V) (root : V) where
  keys : Finset V
  guard : Finset V
  keys_guard : keys ⊆ guard
  temporary : Finset V
  predicate : PartialRows parent root → Prop
  stable : ∀ {base current}, RoundPiece.Keeps base current → predicate base → predicate current

namespace SetupJob

structure Realization (job : SetupJob parent root) (P : PartialRows parent root)
    (reserve : Finset ℤ) (C : ℤ) (Q : P.Patch) : Prop where
  keys : (Q.newRows.map Prod.fst).toFinset = job.keys
  restore : Q.restore = ∅
  temporary : Q.newTemporary = job.temporary
  balanced : Q.Transfer [] []
  prepared : job.predicate Q.apply
  bounds : ∀ a ∈ Q.newRows.map Prod.snd, a ∉ reserve ∧ |a| ≤ C

def Installable (job : SetupJob parent root) (base : PartialRows parent root)
    (ambient : Finset V) (reserve : Finset ℤ) (C : ℤ) : Prop :=
  ∀ old : PartialRows parent root, RoundPiece.Keeps base old →
    (∀ v ∈ old.used, v ∈ ambient) → (∀ v ∈ job.guard, v ∉ old.used) →
    ∃ Q : old.Patch, job.Realization old reserve C Q

def glue : List (SetupJob parent root) → SetupJob parent root
  | [] => ⟨∅,∅,Finset.empty_subset _,∅,fun _ => True,fun _ _ => trivial⟩
  | A :: rest => ⟨A.keys ∪ (glue rest).keys,A.guard ∪ (glue rest).guard,
      Finset.union_subset_union A.keys_guard (glue rest).keys_guard,A.temporary ∪ (glue rest).temporary,
      fun P => A.predicate P ∧ (glue rest).predicate P,
      fun hR hP => ⟨A.stable hR hP.1,(glue rest).stable hR hP.2⟩⟩

theorem glue_predicate {jobs : List (SetupJob parent root)} {P : PartialRows parent root}
    (h : (glue jobs).predicate P) {job : SetupJob parent root} (hj : job ∈ jobs) :
    job.predicate P := by
  induction jobs with
  | nil => exact (List.not_mem_nil hj).elim
  | cons A rest ih =>
    rcases List.mem_cons.mp hj with rfl|ht
    · exact h.1
    · exact ih h.2 ht

theorem glue_keys_iff {jobs : List (SetupJob parent root)} (v : V) :
    v ∈ (glue jobs).keys ↔ ∃ job ∈ jobs, v ∈ job.keys := by
  induction jobs with
  | nil => simp [glue]
  | cons A rest ih =>
    change v ∈ A.keys ∪ (glue rest).keys ↔ _
    rw [Finset.mem_union,ih]
    exact ⟨fun h => h.elim (fun h => ⟨A,List.mem_cons_self,h⟩)
      (fun ⟨job,hj,hv⟩ => ⟨job,List.mem_cons_of_mem _ hj,hv⟩),
      fun ⟨job,hj,hv⟩ => (List.mem_cons.mp hj).elim (fun h => Or.inl (h ▸ hv))
        (fun h => Or.inr ⟨job,h,hv⟩)⟩

theorem glue_temporary_iff {jobs : List (SetupJob parent root)} (v : V) :
    v ∈ (glue jobs).temporary ↔ ∃ job ∈ jobs, v ∈ job.temporary := by
  induction jobs with
  | nil => simp [glue]
  | cons A rest ih =>
    change v ∈ A.temporary ∪ (glue rest).temporary ↔ _
    rw [Finset.mem_union,ih]
    exact ⟨fun h => h.elim (fun h => ⟨A,List.mem_cons_self,h⟩)
      (fun ⟨job,hj,hv⟩ => ⟨job,List.mem_cons_of_mem _ hj,hv⟩),
      fun ⟨job,hj,hv⟩ => (List.mem_cons.mp hj).elim (fun h => Or.inl (h ▸ hv))
        (fun h => Or.inr ⟨job,h,hv⟩)⟩

theorem Realization.used_iff {job : SetupJob parent root} {P : PartialRows parent root}
    {reserve : Finset ℤ} {C : ℤ} {Q : P.Patch} (h : job.Realization P reserve C Q) (v : V) :
    v ∈ Q.apply.used ↔ v ∈ P.used ∨ v ∈ job.keys := by
  rw [Q.used_append,List.mem_append,← h.keys,List.mem_toFinset]

theorem Realization.temporary_iff {job : SetupJob parent root} {P : PartialRows parent root}
    {reserve : Finset ℤ} {C : ℤ} {Q : P.Patch} (h : job.Realization P reserve C Q) (v : V) :
    v ∈ Q.apply.temporary ↔ v ∈ P.temporary ∨ v ∈ job.temporary := by
  change v ∈ (P.temporary \ Q.restore) ∪ Q.newTemporary ↔ _
  rw [h.restore,h.temporary,Finset.sdiff_empty,Finset.mem_union]

theorem exists_setup_schedule (jobs : List (SetupJob parent root))
    (hDis : jobs.Pairwise (fun A B => Disjoint A.keys B.guard))
    (base P : PartialRows parent root) (hKeep : RoundPiece.Keeps base P)
    (ambient : Finset V) (reserve : Finset ℤ) (C : ℤ)
    (hAmbient : ∀ v ∈ P.used, v ∈ ambient)
    (hDomain : ∀ job ∈ jobs, job.keys ⊆ ambient)
    (hFresh : ∀ job ∈ jobs, ∀ v ∈ job.guard, v ∉ P.used)
    (hInstall : ∀ job ∈ jobs, job.Installable base ambient reserve C) :
    ∃ Q : P.Patch, (glue jobs).Realization P reserve C Q := by
  induction jobs generalizing P with
  | nil =>
    let Q : P.Patch := ⟨[],∅,∅,.nil,.nil,fun _ h => (List.not_mem_nil h).elim,
      fun _ h => (List.not_mem_nil h).elim,Finset.empty_subset _,
      fun _ h => (Finset.notMem_empty _ h).elim,fun _ h => (Finset.notMem_empty _ h).elim,
      fun _ h => (List.not_mem_nil h).elim⟩
    refine ⟨Q,⟨rfl,rfl,rfl,?_,trivial,fun _ h => (List.not_mem_nil h).elim⟩⟩
    simp [PartialRows.Patch.Transfer,PartialRows.Patch.support,PartialRows.Patch.restoredChildren,Q]
  | cons A rest ih =>
    obtain ⟨hc,hTail⟩ := List.pairwise_cons.mp hDis
    obtain ⟨Q,hQ⟩ := hInstall A List.mem_cons_self P hKeep hAmbient (hFresh A List.mem_cons_self)
    have hNode (v : V) (hv : v ∈ Q.apply.used) : v ∈ P.used ∨ v ∈ A.keys := by
      rw [Q.used_append,List.mem_append] at hv
      exact hv.imp id (fun he => hQ.keys ▸ List.mem_toFinset.mpr he)
    have hAmb (v : V) (hv : v ∈ Q.apply.used) : v ∈ ambient :=
      (hNode v hv).elim (hAmbient v) (fun he => hDomain A List.mem_cons_self he)
    have hReady (B : SetupJob parent root) (hB : B ∈ rest) (v : V) (hv : v ∈ B.guard) : v ∉ Q.apply.used := by
      intro h
      exact (hNode v h).elim (hFresh B (List.mem_cons_of_mem _ hB) v hv)
        (fun he => Finset.disjoint_left.mp (hc B hB) he hv)
    obtain ⟨R,hR⟩ := ih hTail Q.apply (hKeep.extend Q) hAmb
      (fun B hB => hDomain B (List.mem_cons_of_mem _ hB)) hReady
      (fun B hB => hInstall B (List.mem_cons_of_mem _ hB))
    refine ⟨Q.compose R,⟨?_,?_,?_,?_,?_,?_⟩⟩
    · change ((Q.newRows ++ R.newRows).map Prod.fst).toFinset = _
      rw [List.map_append,List.toFinset_append,hQ.keys,hR.keys]
      rfl
    · change Q.restore ∪ (R.restore ∩ P.temporary) = _
      simp [hQ.restore,hR.restore]
    · change (Q.newTemporary \ R.restore) ∪ R.newTemporary = _
      rw [hQ.temporary,hR.restore,Finset.sdiff_empty,hR.temporary]
      rfl
    · exact PartialRows.Patch.transfer_compose hQ.balanced hR.balanced
    · rw [PartialRows.Patch.compose_apply]
      exact ⟨A.stable ((RoundPiece.Keeps.refl _).extend R) hQ.prepared,hR.prepared⟩
    · intro a ha
      change a ∈ (Q.newRows ++ R.newRows).map Prod.snd at ha
      rw [List.map_append,List.mem_append] at ha
      exact ha.elim (hQ.bounds a) (hR.bounds a)

end SetupJob

end HarmoniousTrees.Compact
