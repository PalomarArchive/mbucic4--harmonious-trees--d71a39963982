module

public import HarmoniousTrees.Compact.SetupSchedule
public import HarmoniousTrees.Compact.PacketSetup

@[expose] public section

/-! Prepare the fixed rows of a simulated branch and retain its
parameters for the later repair or closing stage. -/

namespace HarmoniousTrees.Compact.SimulatedPlace

variable {V : Type*} [DecidableEq V] {parent : V → V} {root site : V}
  (place : SimulatedPlace parent site)

def setupJob (reserve : Finset ℤ) : SetupJob parent root where
  keys := (List.ofFn place.preliminary).toFinset
  guard := (List.ofFn place.preliminary).toFinset ∪ ((List.ofFn place.free).toFinset ∪ {place.below 7})
  keys_guard := Finset.subset_union_left
  temporary := ∅
  predicate := fun P => site ∈ P.used ∧ ∃ X : ℤ, (X+2*P.value site ∉ reserve) ∧
    ∀ i, place.preliminary i ∈ P.used ∧ P.value (place.preliminary i) = simulatedPrelim (P.value site) X i
  stable := by
    rintro P R hKeep ⟨hs,X,hX,hPre⟩
    have hp := hKeep _ hs
    refine ⟨hp.1,X,?_,?_⟩
    · rwa [hp.2]
    · intro i
      obtain ⟨hu,hv⟩ := hKeep _ (hPre i).1
      exact ⟨hu,hv.trans (hp.2.symm ▸ (hPre i).2)⟩

theorem setupJob_installable (base : PartialRows parent root) (ambient : Finset V)
    (reserve : Finset ℤ) (C : ℤ) (hSite : site ∈ base.used) (hNZ : base.value site ≠ 0)
    (hC : 2*((22*(11+ambient.card+reserve.card)+1 : ℕ):ℤ)+5*|base.value site| ≤ C) :
    (place.setupJob (root := root) reserve).Installable base ambient reserve C := by
  intro P hKeep hAmbient hFresh
  have hp := hKeep _ hSite
  have hPre (i : Fin 11) : place.preliminary i ∉ P.used :=
    hFresh _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)))
  have hFree (i : Fin 3) : place.free i ∉ P.used :=
    hFresh _ (Finset.mem_union_right _ (Finset.mem_union_left _
      (List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩))))
  -- The preliminary assignment is neutral independently of the old colour set.
  obtain ⟨Q,F,hR,hT,hTransfer,hReserve,_,_,_,_,_,hKeys,X,hX,hXBound,hData,hSites,hBounds,hOff⟩ :=
    exists_simulated_packet_setup_transfer P place reserve hp.1 hPre hFree (hp.2.symm ▸ hNZ)
  have hs : site ∈ Q.apply.used := by rw [Q.used_append]; exact List.mem_append_left _ hp.1
  have hVal := Q.value_kept site hp.1
  have hUsed (i : Fin 11) : place.preliminary i ∈ Q.apply.used := by
    rw [Q.used_append,hKeys]
    exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have hXRows : X+2*P.value site ∈ Q.newRows.map Prod.snd := by
    rw [hSites]
    exact List.mem_ofFn.mpr ⟨2,rfl⟩
  have hOldCount : (P.rows.map Prod.snd).toFinset.card ≤ ambient.card := by
    have h : (P.rows.map Prod.fst).toFinset ⊆ ambient := fun _ h => hAmbient _ (List.mem_toFinset.mp h)
    rw [List.toFinset_card_of_nodup P.values_nodup,List.length_map]
    simpa only [List.toFinset_card_of_nodup P.keys_nodup,List.length_map] using Finset.card_le_card h
  have hCount := (Finset.card_union_le (P.rows.map Prod.snd).toFinset reserve).trans
    (Nat.add_le_add_right hOldCount _)
  have hW := hXBound.trans (show ((22*(11+((P.rows.map Prod.snd).toFinset ∪ reserve).card)+1 : ℕ):ℤ) ≤
      ((22*(11+ambient.card+reserve.card)+1 : ℕ):ℤ) by exact_mod_cast (show
        22*(11+((P.rows.map Prod.snd).toFinset ∪ reserve).card)+1 ≤
          22*(11+ambient.card+reserve.card)+1 by omega))
  refine ⟨Q,⟨congrArg List.toFinset hKeys,hR,hT,hTransfer,?_,?_⟩⟩
  · refine ⟨hs,X,?_,?_⟩
    · rw [hVal]
      exact hReserve _ hXRows
    · intro i
      exact ⟨hUsed i,hVal.symm ▸ hData i⟩
  · intro a ha
    refine ⟨hReserve a ha,(hBounds a ha).trans ?_⟩
    rw [hp.2]
    linarith

theorem packet_of_prepared (P : PartialRows parent root) (reserve : Finset ℤ)
    (hPrepared : (place.setupJob (root := root) reserve).predicate P)
    (hSite : site ≠ root) (hPreRoot : ∀ i, place.preliminary i ≠ root)
    (hFree : ∀ i, place.free i ∉ P.used) :
    ∃ F : FreePacket P, F.temporary = ∅ ∧
      F.rows.map Prod.fst = List.ofFn place.free ∧ F.spare = place.below 7 ∧
      ∃ X : ℤ, F.rows.map Prod.snd = [0,P.value site,X+2*P.value site] ∧ X+2*P.value site ∉ reserve := by
  obtain ⟨hp,X,hReserve,hPre⟩ := hPrepared
  have hOne := P.value_nonzero_of_ne_root (hPre 1).1 (hPreRoot 1)
  have hTwo := P.value_nonzero_of_ne_root (hPre 2).1 (hPreRoot 2)
  rw [(hPre 1).2,simulatedPrelim] at hOne
  rw [(hPre 2).2,simulatedPrelim] at hTwo
  let F := FreePacket.simulated P place X hp (fun i => (hPre i).1) (fun i => (hPre i).2)
    hFree (P.value_nonzero_of_ne_root hp hSite) hOne hTwo
  refine ⟨F,rfl,?_,rfl,X,rfl,hReserve⟩
  simp [F,FreePacket.simulated,free,List.ofFn_succ,List.ofFn_zero]

end HarmoniousTrees.Compact.SimulatedPlace
