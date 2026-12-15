module

public import HarmoniousTrees.Compact.StageRunner

@[expose] public section

/-! Run repair requests while protecting the distinct requested labels
until their own repairs are installed. -/

namespace HarmoniousTrees.Compact

structure RepairTask (V : Type*) where
  support : StageBatch V
  colour : ℤ

namespace RepairTask

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

def Independent (A B : RepairTask V) : Prop :=
  A.support.Independent B.support ∧ A.colour ≠ B.colour

def Ready (A : RepairTask V) (P : PartialRows parent root) : Prop :=
  A.support.Ready P ∧ A.colour ∉ P.rows.map Prod.snd

def Installable (A : RepairTask V) (base : PartialRows parent root)
    (ambient : Finset V) (reserve : Finset ℤ) (C missing : ℤ) : Prop :=
  ∀ P : PartialRows parent root, RoundPiece.Keeps base P →
    (∀ v ∈ P.used, v ∈ ambient) → A.Ready P → P.Balanced missing →
    ∃ Q : P.Patch, A.support.Finished P C missing Q ∧
      ∀ a ∈ Q.newRows.map Prod.snd, a = A.colour ∨ a ∉ reserve

theorem exists_repair_schedule (tasks : List (RepairTask V)) (hI : tasks.Pairwise Independent)
    (base P : PartialRows parent root) (hKeep : RoundPiece.Keeps base P)
    (ambient : Finset V) (hAmbient : ∀ v ∈ P.used, v ∈ ambient)
    (hDomain : ∀ A ∈ tasks, A.support.footprint ⊆ ambient)
    (reserve : Finset ℤ) (C missing : ℤ)
    (hReserve : ∀ A ∈ tasks, A.colour ∈ reserve)
    (hOld : P.Balanced missing) (hReady : ∀ A ∈ tasks, A.Ready P)
    (hInstall : ∀ A ∈ tasks, A.Installable base ambient reserve C missing) :
    ∃ Q : P.Patch, (StageBatch.merge (tasks.map RepairTask.support)).Finished P C missing Q ∧
      ∀ a ∈ Q.newRows.map Prod.snd, a ∈ tasks.map RepairTask.colour ∨ a ∉ reserve := by
  induction tasks generalizing P with
  | nil =>
    obtain ⟨Q,hQ⟩ := StageBatch.exists_stage_patch [] List.Pairwise.nil base P hKeep ambient hAmbient
      (by simp) C missing hOld (by simp) (by simp)
    refine ⟨Q,hQ,?_⟩
    intro a ha
    have hh : (Q.newRows.map Prod.fst).toFinset ⊆ ∅ := hQ.footprint
    obtain ⟨entry,he,_⟩ := List.mem_map.mp ha
    exact (Finset.notMem_empty _ (hh (List.mem_toFinset.mpr (List.mem_map_of_mem he)))).elim
  | cons A rest ih =>
    obtain ⟨hCross,hTail⟩ := List.pairwise_cons.mp hI
    obtain ⟨Q,hQ,hQLabel⟩ := hInstall A List.mem_cons_self P hKeep hAmbient
      (hReady A List.mem_cons_self) hOld
    have hOldReady (B : RepairTask V) (hB : B ∈ rest) : B.Ready P :=
      hReady B (List.mem_cons_of_mem _ hB)
    have hInReserve (B : RepairTask V) (hB : B ∈ rest) : B.colour ∈ reserve :=
      hReserve B (List.mem_cons_of_mem _ hB)
    have hNewReady (B : RepairTask V) (hB : B ∈ rest) : B.Ready Q.apply := by
      refine ⟨(hOldReady B hB).1.after (hCross B hB).1 hQ,?_⟩
      rw [Q.values_append,List.mem_append]
      refine not_or_intro (hOldReady B hB).2 ?_
      intro ha
      exact (hQLabel _ ha).elim (fun e => (hCross B hB).2 e.symm) (fun he => he (hInReserve B hB))
    have hNewAmbient (v : V) (hv : v ∈ Q.apply.used) : v ∈ ambient := by
      rw [Q.used_append,List.mem_append] at hv
      exact hv.elim (hAmbient v)
        (fun hu => hDomain A List.mem_cons_self (hQ.footprint (List.mem_toFinset.mpr hu)))
    obtain ⟨R,hR,hRLabel⟩ := ih hTail Q.apply (hKeep.extend Q) hNewAmbient
      (fun B hB => hDomain B (List.mem_cons_of_mem _ hB)) hInReserve hQ.balanced hNewReady
      (fun B hB => hInstall B (List.mem_cons_of_mem _ hB))
    refine ⟨Q.compose R,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
    · change A.support.required ∪ (StageBatch.merge (rest.map RepairTask.support)).required ⊆
        ((Q.newRows ++ R.newRows).map Prod.fst).toFinset
      rw [List.map_append,List.toFinset_append]
      exact Finset.union_subset_union hQ.required hR.required
    · change ((Q.newRows ++ R.newRows).map Prod.fst).toFinset ⊆
        (StageBatch.merge (A.support :: rest.map RepairTask.support)).footprint
      rw [List.map_append,List.toFinset_append]
      have hh := Finset.union_subset_union hQ.footprint hR.footprint
      simpa only [StageBatch.merge,StageBatch.footprint,Finset.union_assoc,Finset.union_left_comm,
        Finset.union_comm] using hh
    · change Q.restore ∪ (R.restore ∩ P.temporary) = _
      have hBefore : (StageBatch.merge (rest.map RepairTask.support)).restore ⊆ P.temporary := by
        apply StageBatch.merge_restore_subset
        intro B hB
        obtain ⟨task,hTask,rfl⟩ := List.mem_map.mp hB
        exact (hOldReady task hTask).1.2
      rw [hQ.restore,hR.restore,Finset.inter_eq_left.mpr hBefore]
      rfl
    · change (Q.newTemporary \ R.restore) ∪ R.newTemporary = _
      simp [hQ.no_temp,hR.no_temp]
    · rw [PartialRows.Patch.compose_apply]
      exact hR.balanced
    · intro a ha
      change a ∈ (Q.newRows ++ R.newRows).map Prod.snd at ha
      rw [List.map_append,List.mem_append] at ha
      exact ha.elim (hQ.magnitude a) (hR.magnitude a)
    · intro a ha
      change a ∈ (Q.newRows ++ R.newRows).map Prod.snd at ha
      rw [List.map_append,List.mem_append] at ha
      rcases ha with ha|ha
      · exact (hQLabel a ha).imp (fun h : a = A.colour => h.symm ▸ List.mem_cons_self) id
      · exact (hRLabel a ha).imp (List.mem_cons_of_mem _) id

end RepairTask

end HarmoniousTrees.Compact
