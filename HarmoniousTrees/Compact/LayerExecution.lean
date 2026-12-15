module

public import HarmoniousTrees.Compact.StageRunner
public import HarmoniousTrees.Compact.RowScaling

@[expose] public section

/-! Run parent-ordered layers of graph batches. A layer may rescale its
existing integer rows before assigning its new vertices. -/

namespace HarmoniousTrees.Compact.StageBatch

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

structure LayerStep (B : StageBatch V) (old next : PartialRows parent root)
    (missing bound : ℤ) : Prop where
  keep : ∀ v ∈ old.used, v ∈ next.used
  scaling : ∃ scale : ℤ, 0 < scale ∧ ∀ v ∈ old.used, next.value v = scale*old.value v
  assigned : ∀ v ∈ B.required, v ∈ next.used
  fresh : ∀ v ∈ next.used, v ∈ old.used ∨ v ∈ B.footprint
  temporary : next.temporary = old.temporary \ B.restore
  balanced : next.Balanced missing
  magnitude : ∀ a ∈ next.rows.map Prod.snd, |a| ≤ bound

theorem Finished.layerStep {B : StageBatch V} {P : PartialRows parent root}
    {C missing : ℤ} {Q : P.Patch} (h : B.Finished P C missing Q)
    (hOld : ∀ a ∈ P.rows.map Prod.snd, |a| ≤ C) : B.LayerStep P Q.apply missing C := by
  refine ⟨?_,⟨1,by decide,fun v hv => by simpa using Q.value_kept v hv⟩,?_,?_,?_,h.balanced,?_⟩
  · intro v hv
    rw [Q.used_append]
    exact List.mem_append_left _ hv
  · intro v hv
    rw [Q.used_append]
    exact List.mem_append_right _ (List.mem_toFinset.mp (h.required hv))
  · intro v hv
    rw [Q.used_append,List.mem_append] at hv
    exact hv.imp id (fun he => h.footprint (List.mem_toFinset.mpr he))
  · change (P.temporary \ Q.restore) ∪ Q.newTemporary = _
    rw [h.restore,h.no_temp,Finset.union_empty]
  · intro a ha
    rw [Q.values_append,List.mem_append] at ha
    exact ha.elim (hOld a) (h.magnitude a)

structure LayerPrefix (initial current : PartialRows parent root) (done : List (StageBatch V))
    (missing bound : ℤ) : Prop where
  kept : ∀ v ∈ initial.used, v ∈ current.used
  scaling : ∃ scale : ℤ, 0 < scale ∧ ∀ v ∈ initial.used, current.value v = scale*initial.value v
  assigned : ∀ v ∈ (merge done).required, v ∈ current.used
  fresh : ∀ v ∈ current.used, v ∈ initial.used ∨ v ∈ (merge done).footprint
  temporary : current.temporary = initial.temporary \ (merge done).restore
  balanced : current.Balanced missing
  magnitude : ∀ a ∈ current.rows.map Prod.snd, |a| ≤ bound

private theorem merge_append (front tail : List (StageBatch V)) :
    merge (front ++ tail) = ⟨(merge front).required ∪ (merge tail).required,
      (merge front).optional ∪ (merge tail).optional,(merge front).restore ∪ (merge tail).restore⟩ := by
  induction front with
  | nil => simp [merge]
  | cons a rest ih => simp [merge,ih,Finset.union_assoc]

theorem LayerPrefix.extend {initial old next : PartialRows parent root} {done : List (StageBatch V)}
    {missing oldBound bound : ℤ} {B : StageBatch V}
    (h : LayerPrefix initial old done missing oldBound) (step : B.LayerStep old next missing bound) :
    LayerPrefix initial next (done ++ [B]) missing bound := by
  have hKeys : (merge (done ++ [B])).required = (merge done).required ∪ B.required := by
    rw [merge_append]
    simp [merge]
  have hFoot : (merge (done ++ [B])).footprint = (merge done).footprint ∪ B.footprint := by
    rw [merge_append]
    simp [merge,footprint,Finset.union_assoc,Finset.union_left_comm,Finset.union_comm]
  have hTemp : (merge (done ++ [B])).restore = (merge done).restore ∪ B.restore := by
    rw [merge_append]
    simp [merge]
  obtain ⟨p,hp,hP⟩ := h.scaling
  obtain ⟨q,hq,hQ⟩ := step.scaling
  have hScaling : ∃ scale : ℤ, 0 < scale ∧ ∀ v ∈ initial.used, next.value v = scale*initial.value v := by
    exact ⟨q*p,mul_pos hq hp,fun v hv => by rw [hQ _ (h.kept v hv),hP _ hv,mul_assoc]⟩
  refine ⟨fun v hv => step.keep v (h.kept v hv),hScaling,?_,?_,?_,step.balanced,step.magnitude⟩
  · intro v hv
    rw [hKeys,Finset.mem_union] at hv
    exact hv.elim (fun hm => step.keep v (h.assigned v hm)) (step.assigned v)
  · intro v hv
    rcases step.fresh v hv with hv|hv
    · exact (h.fresh v hv).imp id (fun he => hFoot.symm ▸ Finset.mem_union_left _ he)
    · exact Or.inr (hFoot.symm ▸ Finset.mem_union_right _ hv)
  · rw [step.temporary,h.temporary,hTemp]
    ext v
    simp only [Finset.mem_sdiff,Finset.mem_union]
    tauto

theorem LayerPrefix.next_ready {initial old : PartialRows parent root} {done : List (StageBatch V)}
    {missing bound : ℤ} {B : StageBatch V} (h : LayerPrefix initial old done missing bound)
    (hInit : B.Ready initial)
    (hDis : Disjoint (merge done).footprint B.footprint)
    (hRestore : Disjoint (merge done).restore B.restore) : B.Ready old := by
  refine ⟨?_,?_⟩
  · intro v hv hu
    exact (h.fresh v hu).elim (hInit.1 v hv) (fun he => Finset.disjoint_left.mp hDis he hv)
  · intro v hv
    rw [h.temporary,Finset.mem_sdiff]
    exact ⟨hInit.2 hv,fun he => Finset.disjoint_left.mp hRestore he hv⟩

theorem disjoint_merge_of_independent {front : List (StageBatch V)} {B : StageBatch V}
    (h : ∀ A ∈ front, A.Independent B) :
    Disjoint (merge front).footprint B.footprint ∧ Disjoint (merge front).restore B.restore := by
  induction front with
  | nil => simp [merge,footprint]
  | cons A rest ih =>
    have ha := h A List.mem_cons_self
    obtain ⟨hB,hR⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have hF : (merge (A::rest)).footprint = A.footprint ∪ (merge rest).footprint := by
      simp [merge,footprint,Finset.union_assoc,Finset.union_left_comm,Finset.union_comm]
    rw [hF]
    exact ⟨Finset.disjoint_union_left.mpr ⟨ha.1,hB⟩,Finset.disjoint_union_left.mpr ⟨ha.2,hR⟩⟩

theorem exists_layer_execution (stages : List (StageBatch V)) (hI : stages.Pairwise Independent)
    (initial : PartialRows parent root) (missing : ℤ) (bounds : ℕ → ℤ)
    (hInit : initial.Balanced missing) (hMagnitude : ∀ a ∈ initial.rows.map Prod.snd, |a| ≤ bounds 0)
    (hReady : ∀ B ∈ stages, B.Ready initial)
    (hRun : ∀ (front back : List (StageBatch V)) (B : StageBatch V),
      stages = front ++ B :: back → ∀ old : PartialRows parent root,
      LayerPrefix initial old front missing (bounds front.length) →
      B.Ready old → ∃ next : PartialRows parent root, B.LayerStep old next missing
        (bounds (front.length+1))) :
    ∃ final : PartialRows parent root, LayerPrefix initial final stages missing (bounds stages.length) := by
  have step_count : ∀ k ≤ stages.length,
      ∃ current : PartialRows parent root, LayerPrefix initial current (stages.take k) missing (bounds k) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨initial,⟨fun _ h => h,⟨1,by decide,fun _ _ => by simp⟩,
        fun _ h => (Finset.notMem_empty _ h).elim,fun _ h => Or.inl h,
        by simp [merge],hInit,hMagnitude⟩⟩
    | succ k ih =>
      have hk' : k < stages.length := by omega
      obtain ⟨old,hOld⟩ := ih hk'.le
      let B := stages[k]
      let front := stages.take k
      let back := stages.drop (k+1)
      have hList : stages = front ++ B :: back := by
        have hh := List.take_append_drop k stages
        rw [List.drop_eq_getElem_cons hk'] at hh
        exact hh.symm
      have hTake : stages.take (k+1) = front ++ [B] := List.take_succ_eq_append_getElem hk'
      have hLen : front.length = k := by simp [front,Nat.min_eq_left hk'.le]
      have hi : ∀ A ∈ front, A.Independent B := by
        rw [hList,List.pairwise_append] at hI
        exact fun A hA => hI.2.2 A hA B List.mem_cons_self
      obtain ⟨hDis,hRest⟩ := disjoint_merge_of_independent hi
      have hIn : B ∈ stages := List.getElem_mem hk'
      have hR := hOld.next_ready (hReady B hIn) hDis hRest
      have hOldFront : LayerPrefix initial old front missing (bounds front.length) := by
        rw [hLen]
        exact hOld
      obtain ⟨next,hNext⟩ := hRun front back B hList old hOldFront hR
      refine ⟨next,?_⟩
      rw [hTake,← hLen]
      exact hOldFront.extend hNext
  simpa only [List.take_length] using step_count stages.length le_rfl

end HarmoniousTrees.Compact.StageBatch
