module

public import HarmoniousTrees.Compact.ReservoirReservedLeaves
public import HarmoniousTrees.Compact.ReservoirDigitInventory
public import HarmoniousTrees.Compact.ProviderExtensions

@[expose] public section

/-! Select the actual graph leaves for digits, provider corrections, and
the fixed or guarded steps. All selections are injective on the demands. -/

namespace HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout

variable {V U : Type*} [Fintype V] [DecidableEq V] [DecidableEq U] {G : SimpleGraph V} {T : SimpleGraph U}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset U} (seed : core.RequestSeed available)
variable {M : ℕ} (layout : RequestLayout core seed M)

noncomputable abbrev ProviderDemands (extended : Finset core.providers) :=
  ProviderAllocation.BatchLeafDemand (requests := (Finset.univ : Finset (RequestIndex core seed))) ⊕ ProviderOpposite.Demand extended

noncomputable def providerDemandParent (extended : Finset core.providers) : ProviderDemands core seed extended → core.providers :=
  Sum.elim (layout.allocation.batchLeafParent (vertexSlots core layout))
    (ProviderOpposite.extensionParent (vertexSlots core layout) extended)

theorem choose_reservoir_provider_leaves (hB : 100 ≤ B) (extended : Finset core.providers)
    (embed : V ↪ U) (ambientAvailable : U → Finset U)
    (hAmbient : ∀ v, ambientAvailable (embed v) = available v)
    (hGraphLeaves : ∀ v w, w ∈ ambientAvailable v → IsLeafAt T w v)
    (hMany : ∀ v ∈ candidates, 4 * B ≤ (available v).card) :
    ∃ selected : ProviderDemands core seed extended ↪ U,
      (∀ d, let parent := (providerDemandParent core seed layout extended d).val
        selected d ∈ reservedAt core (available := available) parent ∧ IsLeafAt T (selected d) (embed parent)) ∧
      ∀ v : core.providers,
        (reservedAt core (available := available) v.val \ Finset.univ.map selected).card =
          (reservedAt core (available := available) (ProviderOpposite.opposite (vertexSlots core layout) v).val \
            Finset.univ.map selected).card := by
  classical
  let project : core.providers ↪ U := (⟨Subtype.val, Subtype.val_injective⟩ : core.providers ↪ V).trans embed
  let reserved (u : U) : Finset U := if h : ∃ v : core.providers, project v = u then
    reservedAt core (available := available) h.choose.val else ∅
  have hProject (v : core.providers) : reserved (project v) = reservedAt core (available := available) v.val := by
    have h : ∃ w : core.providers, project w = project v := ⟨v, rfl⟩
    change (if hw : ∃ w : core.providers, project w = project v then reservedAt core (available := available) hw.choose.val else ∅) = _
    rw [dite_eq_left h, project.injective h.choose_spec]
  have hAt (u w : U) (hw : w ∈ reserved u) : IsLeafAt T w u := by
    by_cases h : ∃ v : core.providers, project v = u
    · obtain ⟨v, rfl⟩ := h
      rw [hProject] at hw
      exact hGraphLeaves (embed v.val) w (by rw [hAmbient]; exact reservedAt_subset core v.val hw)
    · change w ∈ (if hv : ∃ v : core.providers, project v = u then reservedAt core (available := available) hv.choose.val else ∅) at hw
      rw [dite_eq_right h] at hw
      exact (Finset.notMem_empty _ hw).elim
  obtain ⟨selected, hSel⟩ := layout.allocation.exists_reserve_leaf_selection (vertexSlots core layout) extended project
    reserved hB hAt (fun v => by rw [hProject, reservedAt_card core hMany v])
  refine ⟨selected, ?_, ?_⟩
  · intro d
    have hd := hSel d
    have hp : Sum.elim (project ∘ layout.allocation.batchLeafParent (vertexSlots core layout))
        (project ∘ ProviderOpposite.extensionParent (vertexSlots core layout) extended) d =
        project (providerDemandParent core seed layout extended d) := by cases d <;> rfl
    rw [hp, hProject] at hd
    exact hd
  · intro v
    have hSizes (w : core.providers) : (reserved (project w)).card =
        (reserved (project (ProviderOpposite.opposite (vertexSlots core layout) w))).card := by
      rw [hProject, hProject, reservedAt_card core hMany w, reservedAt_card core hMany]
    have hEq := layout.allocation.remaining_reserve_counts_equal (vertexSlots core layout) extended project reserved hAt
      selected (fun d => (hSel d).1) hSizes v
    rw [hProject, hProject] at hEq
    exact hEq

theorem choose_reservoir_fixed_leaves (embed : V ↪ U) (ambientAvailable : U → Finset U)
    (hAmbient : ∀ v, ambientAvailable (embed v) = available v)
    (hGraphLeaves : ∀ v w, w ∈ ambientAvailable v → IsLeafAt T w v)
    (guardParent : V) (hGuardHub : guardParent ∈ hubs) (hMany : ∀ v ∈ candidates, 4 * B ≤ (available v).card)
    {nSpecial nGuards : ℕ} (hSpecial : 70 + nSpecial ≤ 4 * B) (hGuards : nGuards ≤ (available guardParent).card) :
    ∃ selected : Fin (70 + nSpecial) ⊕ Fin nGuards ↪ U,
      ∀ d, let v := Sum.elim (fun _ => core.high) (fun _ => guardParent) d
        selected d ∈ available v ∧ IsLeafAt T (selected d) (embed v) := by
  have hNe : embed core.high ≠ embed guardParent := fun h => core.highNonhub ((embed.injective h).symm ▸ hGuardHub)
  have hHigh := hMany core.high (core.marked _ (Finset.mem_insert_self _ _)).1
  obtain ⟨selected, hSelected⟩ := choose_two_leaf_quotas ambientAvailable hGraphLeaves (embed core.high) (embed guardParent) hNe
    (nQ := 70 + nSpecial) (nGuard := nGuards) (by rw [hAmbient]; exact hSpecial.trans hHigh) (by rwa [hAmbient])
  refine ⟨selected, ?_⟩
  rintro (d | d)
  · simpa only [Sum.elim_inl, hAmbient] using hSelected (.inl d)
  · simpa only [Sum.elim_inr, hAmbient] using hSelected (.inr d)

noncomputable def directLeavesSet : Finset U := ((matched core seed).flatMap MatchedChildren.directLeaves).toFinset

theorem direct_leaf_roles (owner : U → V) (hOwner : ∀ u w, w ∈ available u → owner w = u)
    (d : directLeavesSet core seed) : d.val ∈ available (owner d.val) ∧ d.val ∉ reservedAt core (available := available) (owner d.val) := by
  obtain ⟨m, hm, hd⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp d.property)
  have hRole : m.left = .inr d.val ∨ m.right = .inr d.val := by
    cases m <;> simp_all [MatchedChildren.directLeaves, MatchedChildren.left, MatchedChildren.right]
  exact ⟨matched_leaf_available core seed owner hOwner m hm d.val hRole,
    matched_leaf_not_reserved core seed owner hOwner m hm d.val hRole⟩

theorem reserve_picks_disjoint_direct (extended : Finset core.providers) (owner : U → V)
    (hOwner : ∀ u w, w ∈ available u → owner w = u) (selected : ProviderDemands core seed extended ↪ U)
    (hSelected : ∀ d, selected d ∈ reservedAt core (available := available) (providerDemandParent core seed layout extended d).val) :
    ∀ d k, selected d ≠ (k : directLeavesSet core seed).val := by
  intro d k he
  have hv := hOwner _ _ (reservedAt_subset core _ (hSelected d))
  have hMem := hSelected d
  rw [he, ← hv, he] at hMem
  exact (direct_leaf_roles core seed owner hOwner k).2 hMem

noncomputable abbrev RouteDemands (extended : Finset core.providers) (nSpecial nGuards : ℕ) :=
  (ProviderDemands core seed extended ⊕ (Fin (70 + nSpecial) ⊕ Fin nGuards)) ⊕ directLeavesSet core seed

noncomputable def routeDemandParent (extended : Finset core.providers) (guardParent : V) {nSpecial nGuards : ℕ}
    (owner : U → V) : RouteDemands core seed extended nSpecial nGuards → V :=
  Sum.elim (Sum.elim (fun d => (providerDemandParent core seed layout extended d).val)
    (Sum.elim (fun _ => core.high) (fun _ => guardParent))) (owner ∘ Subtype.val)

theorem choose_reservoir_route_leaves (hB : 100 ≤ B) (extended : Finset core.providers)
    (embed : V ↪ U) (ambientAvailable : U → Finset U)
    (hAmbient : ∀ v, ambientAvailable (embed v) = available v)
    (hGraphLeaves : ∀ v w, w ∈ ambientAvailable v → IsLeafAt T w v)
    (owner : U → V) (hOwner : ∀ v w, w ∈ available v → owner w = v)
    (hDirectAway : ∀ d : directLeavesSet core seed, owner d.val ∉ insert core.high hubs)
    (guardParent : V) (hGuardHub : guardParent ∈ hubs) (hMany : ∀ v ∈ candidates, 4 * B ≤ (available v).card)
    {nSpecial nGuards : ℕ} (hSpecial : 70 + nSpecial ≤ 4 * B) (hGuards : nGuards ≤ (available guardParent).card) :
    ∃ chosen : RouteDemands core seed extended nSpecial nGuards ↪ U,
      (∀ d : directLeavesSet core seed, chosen (.inr d) = d.val) ∧
      (∀ d : ProviderDemands core seed extended,
        chosen (.inl (.inl d)) ∈ reservedAt core (available := available) (providerDemandParent core seed layout extended d).val) ∧
      (∀ d, let p := routeDemandParent core seed layout extended guardParent owner d
        chosen d ∈ available p ∧ IsLeafAt T (chosen d) (embed p)) ∧
      ∀ v : core.providers,
        (reservedAt core (available := available) v.val \ Finset.univ.map chosen).card =
          (reservedAt core (available := available) (ProviderOpposite.opposite (vertexSlots core layout) v).val \
            Finset.univ.map chosen).card := by
  classical
  obtain ⟨provider, hp, hSame⟩ := choose_reservoir_provider_leaves core seed layout hB extended embed ambientAvailable hAmbient hGraphLeaves hMany
  obtain ⟨fixed, hf⟩ := choose_reservoir_fixed_leaves core embed ambientAvailable hAmbient hGraphLeaves guardParent hGuardHub hMany hSpecial hGuards
  let pOwner (d : ProviderDemands core seed extended) := (providerDemandParent core seed layout extended d).val
  let fOwner : Fin (70 + nSpecial) ⊕ Fin nGuards → V := Sum.elim (fun _ => core.high) (fun _ => guardParent)
  have hFixedOwner (d) : fOwner d ∈ insert core.high hubs := by
    cases d with
    | inl d => exact Finset.mem_insert_self _ _
    | inr d => exact Finset.mem_insert_of_mem hGuardHub
  have hProviderOwner (d) : pOwner d ∉ insert core.high hubs := by
    intro he
    have hv := (providerDemandParent core seed layout extended d).property
    rcases Finset.mem_insert.mp he with he | hg
    · exact core.highNotProvider (he ▸ hv)
    · exact Finset.disjoint_left.mp core.hubsDisjoint hg hv
  have hPF : ∀ a b, provider a ≠ fixed b := leaf_selections_disjoint provider fixed (embed ∘ pOwner) (embed ∘ fOwner)
    (fun d => (hp d).2) (fun d => (hf d).2) (fun a b he => hProviderOwner a ((embed.injective he).symm ▸ hFixedOwner b))
  let direct : directLeavesSet core seed ↪ U := ⟨Subtype.val, Subtype.val_injective⟩
  have hDirectLeaf (d : directLeavesSet core seed) : IsLeafAt T (direct d) (embed (owner d.val)) :=
    hGraphLeaves _ _ (by rw [hAmbient]; exact (direct_leaf_roles core seed owner hOwner d).1)
  have hFD : ∀ a b, fixed a ≠ direct b := leaf_selections_disjoint fixed direct (embed ∘ fOwner) (embed ∘ owner ∘ Subtype.val)
    (fun d => (hf d).2) hDirectLeaf (fun a b he => by
      have he' : fOwner a = owner b.val := embed.injective he
      apply hDirectAway b
      rw [← he']
      exact hFixedOwner a)
  have hPD := reserve_picks_disjoint_direct core seed layout extended owner hOwner provider (fun d => (hp d).1)
  let nonDirect := disjointDemandEmbedding provider fixed hPF
  have hD : ∀ a b, nonDirect a ≠ direct b := by
    rintro (d | d) b
    · exact hPD d b
    · exact hFD d b
  let chosen := disjointDemandEmbedding nonDirect direct hD
  refine ⟨chosen, fun _ => rfl, fun d => (hp d).1, ?_, ?_⟩
  · rintro ((d | d) | d)
    · exact ⟨reservedAt_subset core _ (hp d).1, (hp d).2⟩
    · exact hf d
    · exact ⟨(direct_leaf_roles core seed owner hOwner d).1, hDirectLeaf d⟩
  · have hReplace (v : core.providers) : reservedAt core (available := available) v.val \ Finset.univ.map chosen =
        reservedAt core (available := available) v.val \ Finset.univ.map provider := by
      ext w
      have hIn (hw : w ∈ reservedAt core (available := available) v.val) :
          w ∈ Finset.univ.map chosen ↔ w ∈ Finset.univ.map provider := by
        constructor
        · intro h
          obtain ⟨d, _, rfl⟩ := Finset.mem_map.mp h
          rcases d with (d | d) | d
          · exact Finset.mem_map_of_mem _ (Finset.mem_univ d)
          · have hV := hOwner v.val (fixed d) (reservedAt_subset core _ hw)
            have hf' := hOwner _ _ (hf d).1
            have hFixed : fOwner d = v.val := hf'.symm.trans hV
            rcases Finset.mem_insert.mp (hFixed ▸ hFixedOwner d) with he | he
            · exact (core.highNotProvider (he ▸ v.property)).elim
            · exact (Finset.disjoint_left.mp core.hubsDisjoint he v.property).elim
          · have hV := hOwner v.val d.val (reservedAt_subset core _ hw)
            rw [← hV] at hw
            exact ((direct_leaf_roles core seed owner hOwner d).2 hw).elim
        · intro h
          obtain ⟨d, _, rfl⟩ := Finset.mem_map.mp h
          exact Finset.mem_map.mpr ⟨.inl (.inl d), Finset.mem_univ _, rfl⟩
      exact ⟨fun h => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h).1, fun hh => (Finset.mem_sdiff.mp h).2 ((hIn (Finset.mem_sdiff.mp h).1).mpr hh)⟩,
        fun h => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h).1, fun hh => (Finset.mem_sdiff.mp h).2 ((hIn (Finset.mem_sdiff.mp h).1).mp hh)⟩⟩
    intro v
    rw [hReplace, hReplace]
    exact hSame v

theorem selected_hub_leaves_are_guards (extended : Finset core.providers) (guardParent : V) (hGuard : guardParent ∈ hubs)
    (owner : U → V) (hOwner : ∀ v w, w ∈ available v → owner w = v)
    (hDirectAway : ∀ d : directLeavesSet core seed, owner d.val ∉ hubs)
    {nSpecial nGuards : ℕ} (chosen : RouteDemands core seed extended nSpecial nGuards ↪ U)
    (hDirect : ∀ d : directLeavesSet core seed, chosen (.inr d) = d.val)
    (hChosen : ∀ d, chosen d ∈ available (routeDemandParent core seed layout extended guardParent owner d)) (w : U) :
    (w ∈ Set.range chosen ∧ owner w ∈ hubs) ↔ ∃ i : Fin nGuards, chosen (.inl (.inr (.inr i))) = w := by
  constructor
  · rintro ⟨⟨d, rfl⟩, hHub⟩
    rcases d with (d | d) | d
    · have hv := hOwner _ _ (hChosen (.inl (.inl d)))
      rw [hv] at hHub
      exact (Finset.disjoint_left.mp core.hubsDisjoint hHub (providerDemandParent core seed layout extended d).property).elim
    · rcases d with d | d
      · have h := hOwner _ _ (hChosen (.inl (.inr (.inl d))))
        rw [h] at hHub
        exact (core.highNonhub hHub).elim
      · exact ⟨d, rfl⟩
    · rw [hDirect d] at hHub
      exact (hDirectAway d hHub).elim
  · rintro ⟨i, rfl⟩
    exact ⟨⟨.inl (.inr (.inr i)), rfl⟩, (hOwner _ _ (hChosen (.inl (.inr (.inr i))))).symm ▸ hGuard⟩

end HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed
