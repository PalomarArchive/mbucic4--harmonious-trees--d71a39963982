module

public import HarmoniousTrees.Compact.ClosingBatch
public import HarmoniousTrees.Compact.ClosingBudget
public import HarmoniousTrees.Compact.CompleteClosing
public import HarmoniousTrees.Compact.CompleteOneHub

@[expose] public section

/-! Choose the coordinates of one graph batch and install it with a
bound common to the whole layer. -/

namespace HarmoniousTrees.Compact.PreparedClosing

open RootedChains TwoRootedChains ClosingLayout
open scoped BigOperators

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base : PartialRows parent root} (pieces : Fin 3 → PreparedClosing base)

theorem installable_from_closing (exposed positives negatives : List V)
    (hShape : (shape pieces exposed ((positives ++ negatives).toFinset)).Pairwise shapeDisjoint)
    (hExposedN : exposed.Nodup) (hPoolN : (positives ++ negatives).Nodup)
    (hParents : ∀ v ∈ exposed ++ (positives ++ negatives), parent v ∈ base.used)
    {A B : ℤ} (hAB : 0 ≤ A*B) (hMoves : B ≠ -A)
    (hPos : ∀ v ∈ positives, base.value (parent v) = B)
    (hNeg : ∀ v ∈ negatives, base.value (parent v) = -A)
    (ambient : Finset V)
    (hDomain : (batch pieces exposed ((positives ++ negatives).toFinset)).footprint ⊆ ambient)
    (sites : ℕ) (H missing : ℤ) (hH : 0 ≤ H)
    (hBase : ∀ a ∈ base.rows.map Prod.snd, |a| ≤ H)
    (hSize : (∑ i : Fin 3, ((pieces i).group.rows.length+(pieces i).negative.length)) +
      exposed.length + (ClosingLayout.B (fun i => (pieces i).group) 0+A*B).toNat ≤ sites)
    (hCoeffs : ∀ i, (pieces i).group.terminal.coeff.1 ≤ sites ∧ (pieces i).group.terminal.coeff.2 ≤ sites)
    (hRaw : ∀ i r, r ∈ (pieces i).group.rows → rowBound sites H r)
    (hOff : ∀ i, |(pieces i).group.terminal.offset| ≤ H)
    (hNegOff : ∀ i o, o ∈ (pieces i).negative → |o| ≤ H)
    (hClosing : ∀ S : Finset ℤ,
      let ord := exposed.map (base.value ∘ parent)
      ∃ path cycles,
        (path ++ stepShifts cycles).Perm ord ∧ (labels Int.add 0 path).Nodup ∧
        (cycles.map Prod.fst).Nodup ∧ (cycles.map Prod.snd).Perm (cycles.map Prod.fst) ∧
        (∀ x ∈ cycles.map Prod.fst, x ∉ S ∧
          |x| ≤ ((ord.length*(S.card+ord.length)+1 : ℕ):ℤ)+(ord.length:ℤ)*H) ∧
        ∃ Q : IntegralClosing (fun i => (pieces i).group) path (fun i => (pieces i).negative)
          (S ∪ (cycles.map Prod.fst).toFinset) A B,
          Q.interval.arrows.length ≤ positives.length ∧
            (A = 0 ∨ Q.interval.arrows.length ≤ negatives.length)) :
    (batch pieces exposed ((positives ++ negatives).toFinset)).Installable base ambient
      (closingLayerCap ambient.card sites H) missing := by
  classical
  intro P hKeep hAmbient hReady hBalanced
  let S := (P.rows.map Prod.snd).toFinset
  let ord := exposed.map (base.value ∘ parent)
  let g := fun i => (pieces i).group
  let negative := fun i => (pieces i).negative
  let pool := (positives ++ negatives).toFinset
  let cap := (ClosingLayout.B g 0+A*B).toNat
  change (∑ i : Fin 3, ((pieces i).group.rows.length+(pieces i).negative.length)) +
    exposed.length + cap ≤ sites at hSize
  have hCapBound : cap ≤ sites := by omega
  have hOrd (d : ℤ) (hd : d ∈ ord) : |d| ≤ H := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hd
    exact hBase _ (base.value_mem_rows (hParents _ (List.mem_append_left _ hv)))
  have hUsedCard : S.card ≤ ambient.card := by
    have hh : (P.rows.map Prod.fst).toFinset ⊆ ambient :=
      fun _ h => hAmbient _ (List.mem_toFinset.mp h)
    change (P.rows.map Prod.snd).toFinset.card ≤ ambient.card
    rw [List.toFinset_card_of_nodup P.values_nodup,List.length_map]
    simpa only [List.toFinset_card_of_nodup P.keys_nodup,List.length_map] using Finset.card_le_card hh
  obtain ⟨path,cycles,hSteps,hPath,hCycN,hCyc,hCycFresh,Q,hPosSize,hNegSize⟩ := hClosing S
  let choices := (cycles.map Prod.fst).toFinset
  have hLen : path.length+(stepShifts cycles).length = exposed.length := by
    simpa only [List.length_append,List.length_map,ord] using hSteps.length_eq
  have hCycleLen : cycles.length ≤ exposed.length := by
    simp only [stepShifts,List.length_map] at hLen
    omega
  have hCountBound : exposed.length ≤ sites := by omega
  have hCCount : choices.card ≤ sites := by
    refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map]
    exact hCycleLen.trans hCountBound
  have hcQ : Q.capacity ≤ cap := by
    have hh : (cap:ℤ) = ClosingLayout.B g 0+A*B :=
      Int.toNat_of_nonneg (add_nonneg (B_pos g 0).le hAB)
    have he := Q.capacity_bound
    rw [← hh] at he
    exact_mod_cast he
  have hSites : Fintype.card (SignedSite g (closingOffsets path Q.capacity) negative) ≤ sites := by
    rw [Q.signed_site_count]
    change (∑ i : Fin 3, ((pieces i).group.rows.length+(pieces i).negative.length)) +
      path.length + Q.capacity ≤ sites
    omega
  have hPathShift (d : ℤ) (hd : d ∈ path) : |d| ≤ H :=
    hOrd d (hSteps.mem_iff.mp (List.mem_append_left _ hd))
  have hCard' : (S ∪ choices).card ≤ ambient.card+sites :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add hUsedCard hCCount)
  have ⟨hReserved,hAux⟩ := Q.closingLayerCap_controls ambient.card sites hH hCard' hSites
    (hcQ.trans hCapBound) hCoeffs hRaw hOff hNegOff (by omega : path.length ≤ sites)
    hPathShift choices hCCount
  have hCycleCap (a : ℤ) (ha : a ∈ cycles.map Prod.fst) :
      |a| ≤ closingLayerCap ambient.card sites H := by
    have hh := (hCycFresh a ha).2
    apply IntegralClosing.closingLayerCap_cycle hH hCountBound
    have he : ord.length = exposed.length := by simp [ord]
    rw [he] at hh
    refine hh.trans (add_le_add ?_ le_rfl)
    exact_mod_cast (show exposed.length*(S.card+exposed.length)+1 ≤
      exposed.length*(ambient.card+exposed.length)+1 from
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right hUsedCard _)) _)
  have hKeepsShift : exposed.map (P.value ∘ parent) = ord := by
    apply List.map_congr_left
    intro v hv
    exact (hKeep _ (hParents _ (List.mem_append_left _ hv))).2
  have hHubsIn (hubs : List V) (hIn : ∀ v ∈ hubs, v ∈ positives ++ negatives) :
      hubs.toFinset ⊆ pool := fun _ h => List.mem_toFinset.mpr (hIn _ (List.mem_toFinset.mp h))
  obtain ⟨hubs,patch,hIn,_,hRound,hBal⟩ := Q.install_round_with_supply pieces cycles exposed positives negatives
    (fun z hz => Finset.mem_union_left _ (List.mem_toFinset.mpr hz)) hCycN hCyc
    (fun z hz => Finset.mem_union_right _ (List.mem_toFinset.mpr hz))
    (fun z hz h => (hCycFresh _ hz).1 (List.mem_toFinset.mpr h))
    hPath hExposedN hPoolN
    (fun v hv => (hKeep _ (hParents _ (List.mem_append_left _ hv))).1)
    (fun v hv => (hKeep _ (hParents _ (List.mem_append_right _ hv))).1)
    ((List.Perm.of_eq hKeepsShift).trans hSteps.symm) hMoves
    (fun v hv => (hKeep _ (hParents _ (List.mem_append_right _ (List.mem_append_left _ hv)))).2.trans
      (hPos v hv))
    (fun v hv => (hKeep _ (hParents _ (List.mem_append_right _ (List.mem_append_right _ hv)))).2.trans
      (hNeg v hv))
    hPosSize hNegSize
    (fun hs hi => roundPlan_graph_disjoint pieces Q cycles exposed hs (hHubsIn hs hi) hShape)
    (fun hs hi a ha => batch_piece_ready pieces Q cycles exposed hs hReady (hHubsIn hs hi) a ha)
    ambient hAmbient
    (fun hs hi a ha => ((piece_key_subset_glue ha).trans
      (batch_footprint_subset pieces Q cycles exposed hs (hHubsIn hs hi))).trans hDomain)
    H (closingLayerCap ambient.card sites H) missing hKeep hBase
    hReserved hCycleCap hAux hBalanced
  exact ⟨patch,batch_plan_finished pieces Q cycles exposed hubs (hHubsIn hubs hIn) hRound hBal⟩

theorem numerical_plan_with_supply (g : Fin 3 → ClosingGroup) (ord : List ℤ)
    (negative : Fin 3 → List ℤ) (S : Finset ℤ) {A B H : ℤ} (hH : 0 ≤ H)
    (hShift : ∀ d ∈ ord, |d| ≤ H) (hN : ∀ i, (negative i).Nodup)
    (hAB : 0 ≤ A*B) (hInterval : ∀ s d : ℤ, 0 ≤ d → Nonempty (IntervalPath A B s d))
    (positiveSupply negativeSupply : ℕ)
    (hPos : (ClosingLayout.B g 0+A*B).toNat ≤ positiveSupply)
    (hNeg : A = 0 ∨ (ClosingLayout.B g 0+A*B).toNat ≤ negativeSupply) :
    ∃ path cycles,
      (path ++ stepShifts cycles).Perm ord ∧ (labels Int.add 0 path).Nodup ∧
      (cycles.map Prod.fst).Nodup ∧ (cycles.map Prod.snd).Perm (cycles.map Prod.fst) ∧
      (∀ x ∈ cycles.map Prod.fst, x ∉ S ∧
        |x| ≤ ((ord.length*(S.card+ord.length)+1 : ℕ):ℤ)+(ord.length:ℤ)*H) ∧
      ∃ Q : IntegralClosing g path negative (S ∪ (cycles.map Prod.fst).toFinset) A B,
        Q.interval.arrows.length ≤ positiveSupply ∧ (A = 0 ∨ Q.interval.arrows.length ≤ negativeSupply) := by
  obtain ⟨path,cycles,hAll,hPath,_,hCycN,hCyc,hFresh,⟨Q⟩⟩ :=
    exists_complete_integral_closing g ord negative S hH hShift hN hAB hInterval
  have hBound := Q.finite_interval_use
  have hNonneg : 0 ≤ ClosingLayout.B g 0+A*B := add_nonneg (B_pos g 0).le hAB
  rw [← Int.toNat_of_nonneg hNonneg] at hBound
  have hCount : Q.interval.arrows.length ≤ (ClosingLayout.B g 0+A*B).toNat := by
    exact_mod_cast hBound
  exact ⟨path,cycles,hAll,hPath,hCycN,hCyc,hFresh,Q,hCount.trans hPos,hNeg.imp id (hCount.trans ·)⟩

theorem numerical_plan_without_supply (g : Fin 3 → ClosingGroup) (ord : List ℤ)
    (negative : Fin 3 → List ℤ) (S : Finset ℤ) {H : ℤ} (hH : 0 ≤ H)
    (hShift : ∀ d ∈ ord, |d| ≤ H) (hN : ∀ i, (negative i).Nodup)
    (D : ℕ) (hDenominator : ∀ i, (g i).terminal.coeff.2 ≤ D)
    (hOffsets : ∀ i r, r ∈ (g i).seeds → (D.factorial : ℤ) ∣ r.offset)
    (hDiv : ∀ d ∈ ord, (D.factorial : ℤ) ∣ d) :
    ∃ path cycles,
      (path ++ stepShifts cycles).Perm ord ∧ (labels Int.add 0 path).Nodup ∧
      (cycles.map Prod.fst).Nodup ∧ (cycles.map Prod.snd).Perm (cycles.map Prod.fst) ∧
      (∀ x ∈ cycles.map Prod.fst, x ∉ S ∧
        |x| ≤ ((ord.length*(S.card+ord.length)+1 : ℕ):ℤ)+(ord.length:ℤ)*H) ∧
      ∃ Q : IntegralClosing g path negative (S ∪ (cycles.map Prod.fst).toFinset) 0 1,
        Q.interval.arrows.length ≤ 0 ∧ ((0:ℤ) = 0 ∨ Q.interval.arrows.length ≤ 0) := by
  obtain ⟨path,cycles,hAll,hPath,_,hCycN,hCyc,hFresh,Q,_,hEmpty⟩ :=
    exists_complete_one_hub_closing g ord negative S hH hShift hN D hDenominator hOffsets hDiv
  exact ⟨path,cycles,hAll,hPath,hCycN,hCyc,hFresh,Q,by simp [hEmpty],Or.inl rfl⟩

end HarmoniousTrees.Compact.PreparedClosing
