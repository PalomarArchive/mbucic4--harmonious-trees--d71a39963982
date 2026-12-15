module

public import HarmoniousTrees.Compact.InstallRound
public import HarmoniousTrees.Compact.RoundBounds
public import HarmoniousTrees.Compact.HubSupply

@[expose] public section

/-! Realize the interval of a closing round using fresh leaves at the
two distinguished hubs. -/

namespace HarmoniousTrees.Compact.IntegralClosing

open RootedChains TwoRootedChains ClosingLayout

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base P : PartialRows parent root} (pieces : Fin 3 → PreparedClosing base)
  {path : List ℤ} {S : Finset ℤ} {A B : ℤ}

theorem install_round_with_supply
    (Q : IntegralClosing (fun i => (pieces i).group) path
      (fun i => (pieces i).negative) S A B)
    (cycles : List (ℤ × ℤ)) (exposed positives negatives : List V)
    (hSafe : ∀ z ∈ P.rows.map Prod.snd, z ∈ S)
    (hCycleN : (cycles.map Prod.fst).Nodup)
    (hCycleNeutral : (cycles.map Prod.snd).Perm (cycles.map Prod.fst))
    (hCycleIn : ∀ z ∈ cycles.map Prod.fst, z ∈ S)
    (hCycleFresh : ∀ z ∈ cycles.map Prod.fst, z ∉ P.rows.map Prod.snd)
    (hPath : (labels Int.add 0 path).Nodup)
    (hExposedN : exposed.Nodup) (hHubsN : (positives ++ negatives).Nodup)
    (hExposeParents : ∀ v ∈ exposed, parent v ∈ P.used)
    (hHubParents : ∀ v ∈ positives ++ negatives, parent v ∈ P.used)
    (hShift : (exposed.map (P.value ∘ parent)).Perm (path ++ stepShifts cycles))
    (hAB : B ≠ -A)
    (hPos : ∀ v ∈ positives, P.value (parent v) = B)
    (hNeg : ∀ v ∈ negatives, P.value (parent v) = -A)
    (hEnoughPos : Q.interval.arrows.length ≤ positives.length)
    (hEnoughNeg : A = 0 ∨ Q.interval.arrows.length ≤ negatives.length)
    (hGraphI : ∀ hubs : List V, (∀ v ∈ hubs, v ∈ positives ++ negatives) →
      (Q.roundPlan pieces cycles exposed hubs).Pairwise
        (fun m n => Disjoint m.keys n.keys ∧ Disjoint m.restore n.restore))
    (hGraphReady : ∀ hubs : List V, (∀ v ∈ hubs, v ∈ positives ++ negatives) →
      ∀ m ∈ Q.roundPlan pieces cycles exposed hubs,
        (∀ v ∈ m.keys, v ∉ P.used) ∧ m.restore ⊆ P.temporary)
    (ambient : Finset V) (hAmbient : ∀ v ∈ P.used, v ∈ ambient)
    (hDomain : ∀ hubs : List V, (∀ v ∈ hubs, v ∈ positives ++ negatives) →
      ∀ m ∈ Q.roundPlan pieces cycles exposed hubs, m.keys ⊆ ambient)
    (K C missing : ℤ)
    (hStart : RoundPiece.Keeps base P) (hBase : ∀ a ∈ base.rows.map Prod.snd, |a| ≤ K)
    (hSites : ∀ a ∈ Q.reserved, |a| ≤ C)
    (hCycSites : ∀ a ∈ cycles.map Prod.fst, |a| ≤ C)
    (hAux : ∀ i, auxiliaryClosingBound ambient.card
        (Q.reserved ∪ (cycles.map Prod.fst).toFinset).card K (Q.input i) (Q.parameters i) ≤ C)
    (hBalanced : P.Balanced missing) :
    ∃ (hubs : List V) (patch : P.Patch),
      (∀ v ∈ hubs, v ∈ positives ++ negatives) ∧ hubs.length ≤ Q.capacity ∧
      (RoundPiece.glue (Q.roundPlan pieces cycles exposed hubs)).Realization P
        (Q.reserved ∪ (cycles.map Prod.fst).toFinset) (fun a => |a| ≤ C) patch ∧
      patch.apply.Balanced missing := by
  let wanted := stepShifts Q.interval.arrows
  have hLen : wanted.length ≤ Q.capacity := by
    have hl := Q.interval.length_le.trans Q.interval_width
    simpa only [wanted,stepShifts,List.length_map,Int.ofNat_le] using hl
  have hWanted (s : ℤ) (hs : s ∈ wanted) : s = B ∨ s = -A := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hs
    rcases Q.interval.arrows_moves e he with h|h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hNegDemand : (wanted.filter (fun s => s == -A)).length ≤ negatives.length := by
    rcases hEnoughNeg with rfl|hneg
    · have he : wanted.filter (fun s => s == -0) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro s hs
        obtain ⟨hs',hVal⟩ := List.mem_filter.mp hs
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp hs'
        exact Q.interval.arrow_nonzero _ he (by simpa using beq_iff_eq.mp hVal)
      rw [he]
      exact Nat.zero_le _
    · exact List.filter_sublist.length_le.trans (by simpa only [wanted,stepShifts,List.length_map] using hneg)
  obtain ⟨hubs,hHubs,hHubIn,hHubShift⟩ := exists_keys_for_two_shifts (P.value ∘ parent)
    positives negatives hHubsN wanted hAB hPos hNeg hWanted
    (List.filter_sublist.length_le.trans (by simpa only [wanted,stepShifts,List.length_map] using hEnoughPos))
    hNegDemand
  have hIn (v : V) (hv : v ∈ hubs) : v ∈ positives ++ negatives :=
    List.mem_append.mpr (hHubIn v hv)
  obtain ⟨patch,hPatch,hBal⟩ := Q.install_round pieces cycles exposed hubs hSafe hCycleN
    hCycleNeutral hCycleIn hCycleFresh hPath hExposedN hHubs hExposeParents
    (fun v hv => hHubParents v (hIn v hv)) hShift hHubShift (hGraphI hubs hIn)
    (hGraphReady hubs hIn) ambient hAmbient (hDomain hubs hIn) K C missing hStart
    hBase hSites hCycSites hAux hBalanced
  have hHubLen : hubs.length = wanted.length := by
    simpa only [List.length_map] using hHubShift.length_eq
  exact ⟨hubs,patch,hIn,hHubLen ▸ hLen,hPatch,hBal⟩

end HarmoniousTrees.Compact.IntegralClosing
