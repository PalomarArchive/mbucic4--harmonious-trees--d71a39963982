module

public import HarmoniousTrees.Compact.ReservoirResidualInventory
public import HarmoniousTrees.Compact.ReservoirRemainingReserves
public import HarmoniousTrees.Compact.ReservoirSurplus

@[expose] public section

/-! Account for the shifts of all terminal nonhub leaves, preserving the
opposite provider and ordinary pairs after the initial routes are placed. -/

namespace HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout

variable {V U : Type*} [Fintype V] [DecidableEq V] [DecidableEq U] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset U} (seed : core.RequestSeed available)
variable {M : ℕ} (layout : RequestLayout core seed M) [Nonempty (Batch core layout)]

noncomputable def remainingUnmatchedLeaves (picked : Finset U) : List U :=
  ((unmatchedNonhubChildren core seed).filterMap MatchedChildren.leafVertex).filter (fun w => decide (w ∉ picked))

private theorem map_filter_sum_le {A : Type*} (xs : List A) (pick : A → Bool) (f : A → ℤ)
    (h : ∀ x ∈ xs, 0 ≤ f x) : ((xs.filter pick).map f).sum ≤ (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ht := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x (List.mem_cons_self ..)
    by_cases hp : pick x <;> simp [hp, List.sum_cons] <;> omega

theorem terminal_nonhub_shift_inventory (extended : Finset core.providers) (guardParent : V) (hGuardHub : guardParent ∈ hubs)
    (owner : U → V) (hOwner : ∀ v w, w ∈ available v → owner w = v) {nSpecial nGuards : ℕ}
    (chosen : RouteDemands core seed extended nSpecial nGuards ↪ U)
    (hDirect : ∀ d : directLeavesSet core seed, chosen (.inr d) = d.val)
    (hReserve : ∀ d : ProviderDemands core seed extended,
      chosen (.inl (.inl d)) ∈ reservedAt core (available := available) (providerDemandParent core seed layout extended d).val)
    (hChosen : ∀ d, chosen d ∈ available (routeDemandParent core seed layout extended guardParent owner d))
    (hSame : ∀ v : core.providers,
      (reservedAt core (available := available) v.val \ Finset.univ.map chosen).card =
        (reservedAt core (available := available) (ProviderOpposite.opposite (vertexSlots core layout) v).val \
          Finset.univ.map chosen).card)
    (hSort : Antitone (rankedCoreWeights O available rank)) (values : Batch core layout → ℤ)
    (hInjective : Function.Injective (integerLabel core layout values)) (hZero : integerLabel core layout values g = 0)
    (hg : g ∈ hubs) (hQ : 0 < Q) (hB : 0 < B) (hM : 0 < M) (hMQ : M ≤ Q)
    (hValues : ∀ b, values b ∈ Set.Icc (8 * (Q : ℤ)) (9 * (Q : ℤ))) {K : ℕ} (hScale : Q = K * I) :
    let picked := (Finset.univ : Finset (RouteDemands core seed extended nSpecial nGuards)).map chosen
    let label := integerLabel core layout values
    let positive := (remainingUnmatchedLeaves core seed picked).map (label ∘ owner)
    let allPositive := ((unmatchedNonhubChildren core seed).filterMap MatchedChildren.leafVertex).map (label ∘ owner)
    let leftover := (nonhubLeaves core (available := available)).filter (fun w => decide (w ∉ picked))
    (∀ a ∈ positive, 0 < a) ∧ positive.sum ≤ allPositive.sum ∧
      ∃ pairs : List ℤ, (∀ a ∈ pairs, 0 < a ∧ a ≤ 13 * (Q : ℤ)) ∧
        (leftover.map (label ∘ owner)).Perm (positive ++ pairs.flatMap (fun a => [a, -a])) := by
  classical
  intro picked label positive allPositive leftover
  let slot := vertexSlots core layout
  let wraps (v : core.providers) := reservedAt core (available := available) v.val \ picked
  let digit := layout.allocation.batchDigit (m := 12 * (I / B))
  let cycles := (matched core seed).flatMap MatchedChildren.cycleLeaves
  have hSh (i) (_ : i ∈ (Finset.univ : Finset (RequestIndex core seed))) := actualRequestShift_le core seed hg hQ i
  have hQi : 0 < (Q : ℤ) := by exact_mod_cast hQ
  have hMag (v : V) : |label v| ≤ 13 * (Q : ℤ) := integerLabel_abs_le core layout values hM hMQ hSh hValues v
  have hCyc w (hw : w ∈ cycles) : (label ∘ owner) w ≠ 0 ∧ (label ∘ owner) w ≤ 13 * (Q : ℤ) := by
    obtain ⟨m, hm, hw⟩ := List.mem_flatMap.mp hw
    have hRole : m.left = .inr w ∨ m.right = .inr w := by
      cases m <;> simp [MatchedChildren.cycleLeaves, MatchedChildren.left, MatchedChildren.right] at hw ⊢
      exact hw.imp Eq.symm Eq.symm
    have hAway := matched_owner_away_from_high_hubs core seed owner hOwner m hm
    have hNoHub : owner w ∉ hubs := by
      intro hw
      rcases hRole with h | h
      · rw [h] at hAway
        exact hAway.1 (Finset.mem_insert_of_mem hw)
      · rw [h] at hAway
        exact hAway.2 (Finset.mem_insert_of_mem hw)
    refine ⟨?_, (abs_le.mp (hMag _)).2⟩
    intro he
    exact hNoHub ((hInjective (he.trans hZero.symm)).symm ▸ hg)
  have hOpp := matched_integer_shifts core seed layout owner hOwner values hg hQ hB hM hMQ hValues hScale
  obtain ⟨ordinary, hOrdinary, hOrdPerm⟩ := MatchedChildren.all_cycleLeaves_shifts (integerCoreArrow (O := O) label) (label ∘ owner)
    (matched core seed) (13 * (Q : ℤ)) hOpp hCyc
  have hTagged : coreLabel core.providers (ProviderTags.fromSlots slot) core.fixed.label digit values = label :=
    (integerLabel_eq_coreLabel core layout values).symm
  have hPositiveProvider (k : Batch core layout × Bool) : 0 < label (slot.symm (k, false)).val ∧
      label (slot.symm (k, false)).val ≤ 13 * (Q : ℤ) := by
    let v := slot.symm (k, false)
    have hSlot : slot ⟨v.val, v.property⟩ = (k, false) := slot.apply_symm_apply _
    change 0 < label v.val ∧ label v.val ≤ 13 * (Q : ℤ)
    rw [← hTagged, ProviderTags.fromSlots_label_of_mem _ v.property, hSlot]
    simp only [Bool.false_eq_true, ite_false, one_mul]
    have h := provider_magnitude_range hQi (layout.allocation.batchDigit_interval hM hMQ hSh k.1) (hValues k.1) k.2
    exact ⟨(by omega : 0 < 2 * (Q : ℤ)).trans_le h.1, h.2⟩
  obtain ⟨reservePairs, hReservePairs, hReservePerm⟩ := ProviderOpposite.all_paired_reserve_values slot wraps hSame
    core.fixed.label digit values (13 * (Q : ℤ)) (by simpa only [hTagged] using hPositiveProvider)
  have hReserveLabel : ((Finset.univ : Finset core.providers).toList.flatMap (fun v => (wraps v).toList)).map (label ∘ owner) =
      ((Finset.univ : Finset core.providers).toList.flatMap (fun v => (wraps v).toList.map (fun _ => label v.val))) := by
    rw [List.map_flatMap]
    apply List.flatMap_congr
    intro v _
    apply List.map_congr_left
    intro w hw
    have h := hOwner v.val w (reservedAt_subset core _ ((Finset.mem_sdiff.mp (Finset.mem_toList.mp hw)).1))
    simp [h]
  have hInventory := residual_nonhub_inventory core seed layout extended guardParent hGuardHub owner hOwner chosen hDirect hReserve hChosen
  have hPos (a : ℤ) (ha : a ∈ allPositive) : 0 < a := by
    have h := unmatched_nonhub_surplus core seed layout owner hOwner hSort values hg hQ hB hM hMQ hValues hScale
    exact h.1 a (List.mem_append_right _ ha)
  refine ⟨?_, ?_, ordinary ++ reservePairs, ?_, ?_⟩
  · intro a ha
    obtain ⟨w, hIn, rfl⟩ := List.mem_map.mp ha
    exact hPos _ (List.mem_map_of_mem (List.mem_filter.mp hIn).1)
  · exact map_filter_sum_le _ _ _ (fun w hw => (hPos _ (List.mem_map_of_mem hw)).le)
  · intro a ha
    exact (List.mem_append.mp ha).elim (hOrdinary a) (hReservePairs a)
  · refine (hInventory.map (label ∘ owner)).trans ?_
    simp only [List.map_append, List.flatMap_append]
    rw [hReserveLabel]
    have hStock := hOrdPerm.append ((List.Perm.refl positive).append (by simpa only [hTagged] using hReservePerm))
    simp only [List.append_assoc] at hStock ⊢
    exact hStock.trans (List.perm_append_comm_assoc _ _ _)

end HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed
