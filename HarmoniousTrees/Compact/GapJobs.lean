module

public import HarmoniousTrees.Compact.TrunkFill
public import HarmoniousTrees.Compact.IndexedRepairs

@[expose] public section

/-! Restore a family of long gaps between labelled endpoints. Each
interior has disjoint keys and each gap restores its lower boundary. -/

namespace HarmoniousTrees.Compact

variable {V J : Type*} [DecidableEq V] {parent : V → V} {root : V}

structure TrunkGap (parent : V → V) where
  top : V
  bottom : V
  middle : List V
  chain : (top :: middle ++ [bottom]).IsChain (fun u v => parent v = u)
  nodup : middle.Nodup
  long : 54 ≤ middle.length+1

namespace TrunkGap

def job (g : TrunkGap parent) := StageBatch.longGap g.middle g.bottom

def height (n : ℕ) (H : ℤ) : ℤ :=
  140000*((2*n+2 : ℕ):ℤ)+6*(((n+1 : ℕ):ℤ)+2*H)

theorem install (g : TrunkGap parent) (P : PartialRows parent root) (ambient : Finset V)
    (hTop : g.top ∈ P.used) (hBottom : g.bottom ∈ P.temporary)
    (hInside : g.middle.toFinset ⊆ ambient)
    (H : ℤ) (hH : 0 ≤ H) (hBound : ∀ a ∈ P.rows.map Prod.snd, |a| ≤ H) :
    g.job.Installable P ambient (height ambient.card H) 0 := by
  obtain ⟨hq,hq₀⟩ := P.temporary_used _ hBottom
  have hq' := P.value_nonzero_of_ne_root hq hq₀
  have hA := hBound _ (P.value_mem_rows hTop)
  have hB := hBound _ (P.value_mem_rows hq)
  have hLen := g.long
  have hPath := g.chain
  by_cases he : g.top = root
  · have hN := g.nodup
    unfold job
    cases hm : g.middle with
    | nil => simp [hm] at hLen
    | cons v l =>
      rw [hm,List.length_cons] at hLen
      rw [hm] at hN hPath hInside
      have hs := List.isChain_cons_cons.mp hPath
      exact StageBatch.longGap_from_root_installable P l hN hq hq' (hs.1.trans he) hs.2
        (by omega) ambient hInside _ _ (by unfold height; omega)
  · exact StageBatch.longGap_installable P g.middle g.nodup hTop hq (P.value_nonzero_of_ne_root hTop he)
      hq' hPath (by omega) ambient hInside _ _ (by unfold height; omega)

set_option maxHeartbeats 600000 in
theorem run [Fintype J] (g : J → TrunkGap parent)
    (hDis : Pairwise (fun i j => Disjoint (g i).middle.toFinset (g j).middle.toFinset))
    (hInj : Function.Injective (fun i => (g i).bottom))
    (P : PartialRows parent root) (hP : P.Balanced 0)
    (ambient : Finset V) (hUse : ∀ v ∈ P.used, v ∈ ambient)
    (hTop : ∀ i, (g i).top ∈ P.used) (hBottom : ∀ i, (g i).bottom ∈ P.temporary)
    (hInside : ∀ i, (g i).middle.toFinset ⊆ ambient)
    (hFree : ∀ i v, v ∈ (g i).middle → v ∉ P.used)
    (H : ℤ) (hH : 0 ≤ H) (hBound : ∀ a ∈ P.rows.map Prod.snd, |a| ≤ H) :
    ∃ Q : PartialRows parent root, RoundPiece.Keeps P Q ∧ Q.Balanced 0 ∧
      (∀ v, v ∈ Q.used ↔ v ∈ P.used ∨ ∃ i, v ∈ (g i).middle) ∧
      (∀ v, v ∈ Q.temporary ↔ v ∈ P.temporary ∧ ¬ ∃ i, (g i).bottom = v) ∧
      ∀ a ∈ Q.rows.map Prod.snd, |a| ≤ height ambient.card H := by
  classical
  let jobs := (Finset.univ : Finset J).toList.map (fun i => (g i).job)
  have hFoot (i) : (g i).job.footprint = (g i).middle.toFinset := Finset.union_empty _
  have hMem (A) : A ∈ jobs ↔ ∃ i, (g i).job = A := by simp [jobs]
  have hI : jobs.Pairwise StageBatch.Independent := by
    unfold jobs
    rw [List.pairwise_map]
    apply (Finset.univ : Finset J).nodup_toList.imp
    intro i j h
    constructor
    · rw [hFoot,hFoot]
      exact hDis h
    · change Disjoint {(g i).bottom} {(g j).bottom}
      exact Finset.disjoint_singleton.mpr (hInj.ne h)
  obtain ⟨R,hR⟩ := StageBatch.exists_stage_patch jobs hI P P (RoundPiece.Keeps.refl _) ambient hUse
    (by
      intro A hA
      obtain ⟨i,rfl⟩ := (hMem A).mp hA
      rw [hFoot]
      exact hInside i) (height ambient.card H) 0 hP (by
      intro A hA
      obtain ⟨i,rfl⟩ := (hMem A).mp hA
      refine ⟨?_,Finset.singleton_subset_iff.mpr (hBottom i)⟩
      rw [hFoot]
      exact fun v hv => hFree i v (List.mem_toFinset.mp hv)) (by
      intro A hA
      obtain ⟨i,rfl⟩ := (hMem A).mp hA
      exact (g i).install P ambient (hTop i) (hBottom i) (hInside i) H hH hBound)
  have hNone := StageBatch.merge_optional_empty (batches := jobs) (by
    intro A hA
    obtain ⟨i,rfl⟩ := (hMem A).mp hA
    rfl)
  have hKeys : (R.newRows.map Prod.fst).toFinset = (StageBatch.merge jobs).required := by
    apply Finset.Subset.antisymm _ hR.required
    simpa only [StageBatch.footprint,hNone,Finset.union_empty] using hR.footprint
  refine ⟨R.apply,(RoundPiece.Keeps.refl _).extend R,hR.balanced,?_,?_,?_⟩
  · intro v
    rw [R.used_append,List.mem_append,← List.mem_toFinset (l := R.newRows.map Prod.fst),hKeys,
      StageBatch.merge_required_iff]
    simp [jobs,job,StageBatch.longGap]
  · intro v
    change v ∈ (P.temporary \ R.restore) ∪ R.newTemporary ↔ _
    rw [hR.no_temp,Finset.union_empty,Finset.mem_sdiff,hR.restore,StageBatch.merge_restore_iff]
    simp [jobs,job,StageBatch.longGap,eq_comm]
  · intro a ha
    rw [R.values_append,List.mem_append] at ha
    exact ha.elim (fun h => (hBound _ h).trans (by unfold height; omega)) (hR.magnitude a)

end TrunkGap
end HarmoniousTrees.Compact
