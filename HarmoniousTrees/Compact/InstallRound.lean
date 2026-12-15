module

public import HarmoniousTrees.Compact.PreparedClosing
public import HarmoniousTrees.Compact.RoundArrows
public import HarmoniousTrees.Compact.OrdinaryCycles

@[expose] public section

/-! Place the exposed vertices, three actual graph pieces, and any hub
interval in one balanced finite round. -/

namespace HarmoniousTrees.Compact.IntegralClosing

open RootedChains TwoRootedChains ClosingLayout

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base P : PartialRows parent root} (pieces : Fin 3 → PreparedClosing base)
  {path : List ℤ} {S : Finset ℤ} {A B : ℤ}

def roundPlan (Q : IntegralClosing (fun i => (pieces i).group) path
      (fun i => (pieces i).negative) S A B)
    (cycles : List (ℤ × ℤ)) (exposed hubs : List V) : List (RoundPiece V) :=
  [RoundPiece.fromArrows exposed (shiftEdges (Q.coordinates 0) path ++ cycles)
      [Q.coordinates 0] [Q.input 0],
   (pieces 0).roundPiece (Q.input 0) (Q.parameters 0),
   RoundPiece.fromArrows hubs Q.interval.arrows [Q.coordinates 1-Q.deficit] [Q.coordinates 1],
   (pieces 1).roundPiece (Q.input 1) (Q.parameters 1),
   (pieces 2).roundPiece (Q.input 2) (Q.parameters 2)]

theorem install_round
    (Q : IntegralClosing (fun i => (pieces i).group) path
      (fun i => (pieces i).negative) S A B)
    (cycles : List (ℤ × ℤ)) (exposed hubs : List V)
    (hSafe : ∀ z ∈ P.rows.map Prod.snd, z ∈ S)
    (hCycleN : (cycles.map Prod.fst).Nodup)
    (hCycleNeutral : (cycles.map Prod.snd).Perm (cycles.map Prod.fst))
    (hCycleIn : ∀ z ∈ cycles.map Prod.fst, z ∈ S)
    (hCycleFresh : ∀ z ∈ cycles.map Prod.fst, z ∉ P.rows.map Prod.snd)
    (hPath : (labels Int.add 0 path).Nodup)
    (hExposedN : exposed.Nodup) (hHubsN : hubs.Nodup)
    (hExposeParents : ∀ v ∈ exposed, parent v ∈ P.used)
    (hHubParents : ∀ v ∈ hubs, parent v ∈ P.used)
    (hShift : (exposed.map (P.value ∘ parent)).Perm (path ++ stepShifts cycles))
    (hHubShift : (hubs.map (P.value ∘ parent)).Perm (stepShifts Q.interval.arrows))
    (hGraphI : (Q.roundPlan pieces cycles exposed hubs).Pairwise
      (fun m n => Disjoint m.keys n.keys ∧ Disjoint m.restore n.restore))
    (hGraphReady : ∀ m ∈ Q.roundPlan pieces cycles exposed hubs,
      (∀ v ∈ m.keys, v ∉ P.used) ∧ m.restore ⊆ P.temporary)
    (ambient : Finset V) (hAmbient : ∀ v ∈ P.used, v ∈ ambient)
    (hDomain : ∀ m ∈ Q.roundPlan pieces cycles exposed hubs, m.keys ⊆ ambient)
    (K C missing : ℤ)
    (hStart : RoundPiece.Keeps base P) (hBase : ∀ a ∈ base.rows.map Prod.snd, |a| ≤ K)
    (hSites : ∀ a ∈ Q.reserved, |a| ≤ C)
    (hCycSites : ∀ a ∈ cycles.map Prod.fst, |a| ≤ C)
    (hAux : ∀ i, auxiliaryClosingBound ambient.card
        (Q.reserved ∪ (cycles.map Prod.fst).toFinset).card K (Q.input i) (Q.parameters i) ≤ C)
    (hBalanced : P.Balanced missing) :
    ∃ patch : P.Patch,
      (RoundPiece.glue (Q.roundPlan pieces cycles exposed hubs)).Realization P
        (Q.reserved ∪ (cycles.map Prod.fst).toFinset) (fun a => |a| ≤ C) patch ∧
      patch.apply.Balanced missing := by
  let safe := Q.reserved ∪ (cycles.map Prod.fst).toFinset
  let fore (i : Fin 3) := (pieces i).roundPiece (Q.input i) (Q.parameters i)
  let arrows := shiftEdges (Q.coordinates 0) path ++ cycles
  let e := RoundPiece.fromArrows exposed arrows [Q.coordinates 0] [Q.input 0]
  let i := RoundPiece.fromArrows hubs Q.interval.arrows [Q.coordinates 1-Q.deficit] [Q.coordinates 1]
  let plan := Q.roundPlan pieces cycles exposed hubs
  have hPlan : plan = [e,fore 0,i,fore 1,fore 2] := rfl
  have hAR : arrows.map Prod.fst = Q.pathRows ++ cycles.map Prod.fst := by
    rw [List.map_append,shiftEdges_sources]
    rfl
  have hFront : (arrows.map Prod.fst).Nodup := by
    rw [hAR]
    exact List.nodup_append.mpr ⟨Q.pathRows_nodup hPath,hCycleN,fun a ha b hb he =>
      (Q.pathRows_fresh ha) (hCycleIn _ (he.symm ▸ hb))⟩
  have hShift' : (exposed.map (P.value ∘ parent)).Perm (stepShifts arrows) := by
    change (exposed.map (P.value ∘ parent)).Perm
      ((shiftEdges (Q.coordinates 0) path ++ cycles).map (fun e => e.2-e.1))
    rw [List.map_append,← stepShifts,stepShifts_shiftEdges,← stepShifts]
    exact hShift
  have hOrdTransfer : ([Q.coordinates 0] ++ arrows.map Prod.snd).Perm
      (arrows.map Prod.fst ++ [Q.input 0]) := by
    rw [List.map_append,shiftEdges_targets,hAR]
    have hEnd : output Int.add (Q.coordinates 0) path = Q.input 0 := by
      simpa only [add_zero,input,inputOffset,Matrix.cons_val_zero] using
        output_translate (Q.coordinates 0) 0 path
    have h := chain_balance Int.add (Q.coordinates 0) path
    rw [hEnd] at h
    apply List.perm_iff_count.mpr
    intro z
    have hh := congrArg (List.count z) h
    have hc := List.perm_iff_count.mp hCycleNeutral z
    simp only [List.count_append,List.count_cons,List.count_nil,pathRows] at hh ⊢
    omega
  have hForeI {j k : Fin 3} (hn : j ≠ k) : Disjoint (fore j).sites (fore k).sites := by
    apply Finset.disjoint_left.mpr
    intro z hj hk
    exact Q.groupRows_disjoint hn (List.mem_toFinset.mp hj) (List.mem_toFinset.mp hk)
  have hEI : Disjoint e.sites i.sites := by
    apply Finset.disjoint_left.mpr
    intro z he hi
    have he' : z ∈ arrows.map Prod.fst := List.mem_toFinset.mp he
    have hi' : z ∈ Q.interval.arrows.map Prod.fst := List.mem_toFinset.mp hi
    rw [hAR,List.mem_append] at he'
    exact he'.elim (fun hp => Q.pathRows_ne_intervalRows hp hi')
      (fun hc => Q.intervalRows_fresh hi' (hCycleIn _ hc))
  have hEFore (j : Fin 3) : Disjoint e.sites (fore j).sites := by
    apply Finset.disjoint_left.mpr
    intro z he hj
    have he' : z ∈ arrows.map Prod.fst := List.mem_toFinset.mp he
    have hj' : z ∈ Q.groupRows j := List.mem_toFinset.mp hj
    rw [hAR,List.mem_append] at he'
    exact he'.elim (fun hp => Q.pathRows_ne_groupRows hp hj')
      (fun hc => Q.groupRows_fresh hj' (hCycleIn _ hc))
  have hIFore (j : Fin 3) : Disjoint i.sites (fore j).sites := by
    apply Finset.disjoint_left.mpr
    intro z hi hj
    exact Q.intervalRows_ne_groupRows (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj)
  have hDisjoint : plan.Pairwise (fun m n => Disjoint m.sites n.sites) := by
    rw [hPlan]
    simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
      forall_eq,List.Pairwise.nil,and_true]
    exact ⟨⟨hEFore 0,hEI,hEFore 1,hEFore 2⟩,
      ⟨⟨(hIFore 0).symm,hForeI (by decide : (0:Fin 3) ≠ 1),hForeI (by decide : (0:Fin 3) ≠ 2)⟩,
        ⟨⟨hIFore 1,hIFore 2⟩,hForeI (by decide : (1:Fin 3) ≠ 2),fun _ h => h.elim⟩⟩⟩
  have hIndependent : plan.Pairwise RoundPiece.Independent :=
    (hGraphI.and hDisjoint).imp (fun h => ⟨h.1.1,h.1.2,h.2⟩)
  have hPathRes (z : ℤ) (hz : z ∈ Q.pathRows) : z ∈ Q.reserved := by
    obtain ⟨k,rfl⟩ := Q.pathRows_site hz
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (Q.axisIndex 0 k))
  have hIntervalRes (z : ℤ) (hz : z ∈ Q.interval.arrows.map Prod.fst) : z ∈ Q.reserved := by
    obtain ⟨k,rfl⟩ := Q.intervalRows_site hz
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (Q.axisIndex 1 k))
  have hAllProtected : ∀ m ∈ plan, m.sites ⊆ safe := by
    rw [hPlan]
    intro m hm z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl
    · have ha : z ∈ arrows.map Prod.fst := List.mem_toFinset.mp hz
      rw [hAR,List.mem_append] at ha
      exact ha.elim (fun h => Finset.mem_union_left _ (hPathRes z h))
        (fun h => Finset.mem_union_right _ (List.mem_toFinset.mpr h))
    · exact Finset.mem_union_left _ (Q.groupRows_protected (List.mem_toFinset.mp hz))
    · exact Finset.mem_union_left _ (hIntervalRes _ (List.mem_toFinset.mp hz))
    · exact Finset.mem_union_left _ (Q.groupRows_protected (List.mem_toFinset.mp hz))
    · exact Finset.mem_union_left _ (Q.groupRows_protected (List.mem_toFinset.mp hz))
  have hSiteReady : ∀ m ∈ plan, ∀ z ∈ m.sites, z ∉ P.rows.map Prod.snd := by
    rw [hPlan]
    intro m hm z hz ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl
    · have ha : z ∈ arrows.map Prod.fst := List.mem_toFinset.mp hz
      rw [hAR,List.mem_append] at ha
      exact ha.elim (fun h => Q.pathRows_fresh h (hSafe _ ho)) (fun h => hCycleFresh _ h ho)
    · exact Q.groupRows_fresh (List.mem_toFinset.mp hz) (hSafe _ ho)
    · exact Q.intervalRows_fresh (List.mem_toFinset.mp hz) (hSafe _ ho)
    · exact Q.groupRows_fresh (List.mem_toFinset.mp hz) (hSafe _ ho)
    · exact Q.groupRows_fresh (List.mem_toFinset.mp hz) (hSafe _ ho)
  let accept := fun z : ℤ => |z| ≤ C
  have hInstallFore (j : Fin 3) : (fore j).Installable P ambient safe accept :=
    (pieces j).roundPiece_installable _ _ K C ambient safe P hStart hBase (Q.groupRows_nodup j)
      (fun a ha => hSites _ (Q.groupRows_protected ha)) (hAux j)
  have hInstalled : ∀ m ∈ plan, m.Installable P ambient safe accept := by
    rw [hPlan]
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl
    · exact RoundPiece.fromArrows_installable P exposed arrows [Q.coordinates 0] [Q.input 0]
        hExposedN hExposeParents
        hShift' hFront hOrdTransfer ambient safe accept (fun a ha => by
          rw [hAR,List.mem_append] at ha
          exact ha.elim (fun h => hSites _ (hPathRes _ h)) (hCycSites _))
    · exact hInstallFore 0
    · exact RoundPiece.fromArrows_installable P hubs Q.interval.arrows
        [Q.coordinates 1-Q.deficit] [Q.coordinates 1] hHubsN hHubParents
        hHubShift Q.interval.rows_nodup
        (Q.interval.balance.symm.trans (List.perm_append_singleton _ _).symm) ambient safe accept
        (fun a ha => hSites _ (hIntervalRes _ ha))
    · exact hInstallFore 1
    · exact hInstallFore 2
  have hCycle : (RoundPiece.glue plan).output.Perm (RoundPiece.glue plan).input := by
    rw [hPlan]
    have h₀ : evalRaw (Q.input 0) (Q.parameters 0) (pieces 0).group.terminal =
        Q.coordinates 1-Q.deficit := by
      simpa [input,outputOffset,sub_eq_add_neg] using Q.terminal 0
    have h₁ : evalRaw (Q.input 1) (Q.parameters 1) (pieces 1).group.terminal =
        Q.coordinates 2 := by
      simpa [input,outputOffset,show (1:Fin 3)+1 = 2 by decide] using Q.terminal 1
    have h₂ : evalRaw (Q.input 2) (Q.parameters 2) (pieces 2).group.terminal =
        Q.coordinates 0 := by
      simpa [input,outputOffset,show (2:Fin 3)+1 = 0 by decide] using Q.terminal 2
    have he₁ : Q.input 1 = Q.coordinates 1 := by simp [input,inputOffset]
    have he₂ : Q.input 2 = Q.coordinates 2 := by simp [input,inputOffset]
    change [Q.input 0,evalRaw (Q.input 0) (Q.parameters 0) (pieces 0).group.terminal,
      Q.coordinates 1,evalRaw (Q.input 1) (Q.parameters 1) (pieces 1).group.terminal,
      evalRaw (Q.input 2) (Q.parameters 2) (pieces 2).group.terminal].Perm
      [Q.coordinates 0,Q.input 0,Q.coordinates 1-Q.deficit,Q.input 1,Q.input 2]
    rw [h₀,h₁,h₂,he₁,he₂]
    exact List.perm_append_singleton (Q.coordinates 0)
      [Q.input 0,Q.coordinates 1-Q.deficit,Q.coordinates 1,Q.coordinates 2]
  exact RoundPiece.exists_balanced_round plan hIndependent P ambient hAmbient hDomain
    safe accept missing hAllProtected
    (fun j hj => ⟨(hGraphReady j hj).1,(hGraphReady j hj).2,hSiteReady j hj⟩)
    hInstalled hCycle hBalanced

end HarmoniousTrees.Compact.IntegralClosing
