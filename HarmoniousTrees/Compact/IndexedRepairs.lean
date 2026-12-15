module

public import HarmoniousTrees.Compact.FixedClaimTable

@[expose] public section

/-! Realize all fixed-edge requests on indexed sites, recording precisely
which new vertices appear and which temporary edges disappear. -/

namespace HarmoniousTrees.Compact

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

namespace StageBatch

theorem merge_required_iff {batches : List (StageBatch V)} {v : V} :
    v ∈ (merge batches).required ↔ ∃ A ∈ batches, v ∈ A.required := by
  induction batches with
  | nil => simp [merge]
  | cons a l ih => simp [merge,ih]

theorem merge_restore_iff {batches : List (StageBatch V)} {v : V} :
    v ∈ (merge batches).restore ↔ ∃ A ∈ batches, v ∈ A.restore := by
  induction batches with
  | nil => simp [merge]
  | cons a l ih => simp [merge,ih]

theorem merge_optional_empty {batches : List (StageBatch V)}
    (h : ∀ A ∈ batches, A.optional = ∅) : (merge batches).optional = ∅ := by
  induction batches with
  | nil => rfl
  | cons a l ih =>
    rw [merge,h a List.mem_cons_self,ih (fun b hb => h b (List.mem_cons_of_mem a hb)),Finset.union_empty]

end StageBatch

namespace FixedRepair.Requests

variable {base : PartialRows parent root} (S : Requests base)

theorem edges_disjoint {i j : Fin S.claims.length} (h : i < j) :
    Disjoint (S.claims.get i).edges (S.claims.get j).edges :=
  List.pairwise_iff_getElem.mp S.disjoint i j i.isLt j.isLt h

theorem outputs_ne {i j : Fin S.claims.length} (h : i < j) :
    (S.claims.get i).output ≠ (S.claims.get j).output := by
  have hd : S.claims.Pairwise (fun a b => a.output ≠ b.output) :=
    List.pairwise_map.mp S.distinct
  exact List.pairwise_iff_getElem.mp hd i j i.isLt j.isLt h

theorem perform (ready : PartialRows parent root) (ambient : Finset V) (C : ℤ)
    (task : Fin S.claims.length → RepairTask V)
    (hOld : ready.Balanced 0) (hUse : ∀ v ∈ ready.used, v ∈ ambient)
    (hColours : ∀ i, (task i).colour = (S.claims.get i).output)
    (hProtected : ∀ a ∈ ready.rows.map Prod.snd, a ∈ base.rows.map Prod.snd ∨ a ∉ S.reserve)
    (hOptional : ∀ i, (task i).support.optional = ∅)
    (hSites : ∀ i, (task i).support.footprint ⊆ ambient)
    (hDis : ∀ ⦃i j⦄, i < j → (task i).support.Independent (task j).support)
    (hReady : ∀ i, (task i).support.Ready ready)
    (hInstall : ∀ i, (task i).Installable ready ambient S.reserve C 0) :
    ∃ P : PartialRows parent root, RoundPiece.Keeps ready P ∧ P.Balanced 0 ∧
      (∀ v, v ∈ P.used ↔ v ∈ ready.used ∨ ∃ i, v ∈ (task i).support.required) ∧
      (∀ v, v ∈ P.temporary ↔ v ∈ ready.temporary ∧ ¬ ∃ i, v ∈ (task i).support.restore) ∧
      ∀ a ∈ P.rows.map Prod.snd, a ∈ ready.rows.map Prod.snd ∨ |a| ≤ C := by
  let L := List.ofFn task
  have hI : L.Pairwise RepairTask.Independent := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    refine ⟨hDis hij,?_⟩
    rw [hColours,hColours]
    exact S.outputs_ne hij
  have hIn (A : RepairTask V) (hA : A ∈ L) : A.colour ∈ S.reserve := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hA
    rw [hColours]
    exact S.mem_reserve _ (List.get_mem ..)
  obtain ⟨Q,hQ,_⟩ := RepairTask.exists_repair_schedule L hI ready ready (RoundPiece.Keeps.refl _)
    ambient hUse (by
      intro A hA
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hA
      exact hSites i) S.reserve C 0 hIn hOld (by
      intro A hA
      have h := hIn A hA
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hA
      refine ⟨hReady i,fun he => ?_⟩
      have ha := (hProtected _ he).resolve_right (fun hn => hn h)
      rw [hColours] at ha
      exact S.fresh _ (List.get_mem ..) ha) (by
      intro A hA
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hA
      exact hInstall i)
  have hNone : (StageBatch.merge (L.map RepairTask.support)).optional = ∅ := by
    apply StageBatch.merge_optional_empty
    intro B hB
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hB
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hA
    exact hOptional i
  have hKeys : (Q.newRows.map Prod.fst).toFinset =
      (StageBatch.merge (L.map RepairTask.support)).required := by
    apply Finset.Subset.antisymm _ hQ.required
    simpa only [StageBatch.footprint,hNone,Finset.union_empty] using hQ.footprint
  refine ⟨Q.apply,(RoundPiece.Keeps.refl _).extend Q,hQ.balanced,?_,?_,?_⟩
  · intro v
    rw [Q.used_append,List.mem_append,← List.mem_toFinset (l := Q.newRows.map Prod.fst),hKeys,
      StageBatch.merge_required_iff]
    simp [L,List.mem_ofFn]
  · intro v
    change v ∈ (ready.temporary \ Q.restore) ∪ Q.newTemporary ↔ _
    rw [hQ.no_temp,Finset.union_empty,Finset.mem_sdiff,hQ.restore,StageBatch.merge_restore_iff]
    simp [L,List.mem_ofFn]
  · intro a ha
    rw [Q.values_append,List.mem_append] at ha
    exact ha.imp id (hQ.magnitude a)

end FixedRepair.Requests
end HarmoniousTrees.Compact
