module

public import HarmoniousTrees.Compact.ReservoirSetup
public import HarmoniousTrees.Compact.ProviderTags
public import HarmoniousTrees.Compact.ProviderSlots

@[expose] public section

/-! Allocate concrete consecutive provider pairs to the digit requests of the
selected core. The graph itself determines every excluded pair. -/

namespace HarmoniousTrees.Compact

open GroupedRankPairs RankedAffine

variable {V R : Type*} [Fintype V] [DecidableEq V] [DecidableEq R]
variable {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}

namespace ReservoirCoreSetup

variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)

abbrev providerPlan := core.partition.grouped.classPairs none

noncomputable def ownerPair (v : V) : ℕ × ℕ :=
  if hv : v ∉ hubs then (core.partition.grouped.owner (rank ⟨v, hv⟩)).val else (0, 0)

noncomputable def excludedPairs (x : V) : Finset (ℕ × ℕ) :=
  adjacentProviderPairs (G := G) core.providers core.ownerPair x

theorem providerClass_even : (core.partition.classes none).card % 2 = 0 := by
  rw [core.partition.providerClass_card core.hubsDisjoint, core.providerCount]
  omega

theorem providerPlan_count : core.providerPlan.pairs.card = 24 * (I / B) := by
  rw [core.providerPlan.count, core.partition.providerClass_card core.hubsDisjoint, core.providerCount]
  omega

structure ProviderLayout (requests : Finset R) (shift : R → ℕ) (M : ℕ) (starts : R → Finset V) where
  allocation : ProviderAllocation requests shift B Q M core.providerPlan.pairs starts core.excludedPairs
  slots : allocation.CompleteSlots (12 * (I / B))

namespace ProviderLayout

variable {requests : Finset R} {shift : R → ℕ} {M : ℕ} {starts : R → Finset V}

noncomputable def vertexSlots (layout : core.ProviderLayout requests shift M starts) :
    core.providers ≃ (layout.allocation.Batch (12 * (I / B)) × Bool) × Bool :=
  providerVertexSlots (core.partition.providerRankEquiv core.hubsDisjoint) core.providerPlan core.providerClass_even
    layout.slots.pairAt

theorem vertexSlots_pair_owner (layout : core.ProviderLayout requests shift M starts) (v : core.providers) :
    (layout.slots.pairAt (ProviderLayout.vertexSlots core layout v).1).val = core.ownerPair v.val := by
  let pos := (core.providerPlan.pairPositionEquiv core.providerClass_even).symm
  let r := core.partition.providerRankEquiv core.hubsDisjoint v
  have he : core.providerPlan.pairPositionEquiv core.providerClass_even (pos r) = r :=
    (core.providerPlan.pairPositionEquiv core.providerClass_even).apply_symm_apply r
  let p := (pos r).1
  have hp : p.val ∈ core.partition.grouped.pairs := (core.partition.grouped.source p.val).mpr (Or.inl ⟨none, p.property⟩)
  have hNonHub : v.val ∉ hubs := fun h => Finset.disjoint_left.mp core.hubsDisjoint h v.property
  let rv := rank ⟨v.val, hNonHub⟩
  have hr : r.val = rv.val := rfl
  have hOwn : core.partition.grouped.owner rv = ⟨p.val, hp⟩ := by
    apply (core.partition.grouped.owner_eq_iff rv ⟨p.val, hp⟩).mpr
    have he' : (core.providerPlan.pairPositionEquiv core.providerClass_even (p, (pos r).2)).val = rv.val :=
      (congrArg Subtype.val he).trans hr
    cases hs : (pos r).2 with
    | false => exact Or.inl (by simpa only [hs, ConsecutivePairs.pairPositionEquiv_first] using he')
    | true => exact Or.inr (by simpa only [hs, ConsecutivePairs.pairPositionEquiv_second] using he')
  have hPos : (ProviderLayout.vertexSlots core layout v).1 = layout.slots.pairAt.symm p := rfl
  rw [hPos, Equiv.apply_symm_apply, ownerPair, dite_eq_left hNonHub]
  exact (congrArg Subtype.val hOwn).symm

theorem vertexSlots_rank_position (layout : core.ProviderLayout requests shift M starts) (v : core.providers) :
    let pos := ProviderLayout.vertexSlots core layout v
    let pair := layout.slots.pairAt pos.1
    rankOfNonhub rank v.val = if pos.2 then pair.val.2 else pair.val.1 := by
  let p := (core.providerPlan.pairPositionEquiv core.providerClass_even).symm
    (core.partition.providerRankEquiv core.hubsDisjoint v)
  have hp : core.providerPlan.pairPositionEquiv core.providerClass_even p = core.partition.providerRankEquiv core.hubsDisjoint v :=
    (core.providerPlan.pairPositionEquiv core.providerClass_even).apply_symm_apply _
  have hNonHub : v.val ∉ hubs := fun h => Finset.disjoint_left.mp core.hubsDisjoint h v.property
  change rankOfNonhub rank v.val = if p.2 then (layout.slots.pairAt (layout.slots.pairAt.symm p.1)).val.2
    else (layout.slots.pairAt (layout.slots.pairAt.symm p.1)).val.1
  rw [Equiv.apply_symm_apply, rankOfNonhub, dite_eq_left hNonHub]
  have hRank : (core.providerPlan.pairPositionEquiv core.providerClass_even p).val = (rank ⟨v.val, hNonHub⟩).val :=
    congrArg Subtype.val hp
  obtain ⟨pair, side⟩ := p
  cases side
  · rw [ConsecutivePairs.pairPositionEquiv_first] at hRank
    exact hRank.symm
  · rw [ConsecutivePairs.pairPositionEquiv_second] at hRank
    exact hRank.symm

theorem vertexSlots_sign (layout : core.ProviderLayout requests shift M starts) (v : core.providers) :
    (if (ProviderLayout.vertexSlots core layout v).2 then (-1 : ℤ) else 1) =
      reservoirSign core.partition.grouped hubs rank v.val := by
  let pos := ProviderLayout.vertexSlots core layout v
  let pair := layout.slots.pairAt pos.1
  have hOwner := ProviderLayout.vertexSlots_pair_owner core layout v
  have hRank := ProviderLayout.vertexSlots_rank_position core layout v
  have hNonHub : v.val ∉ hubs := fun h => Finset.disjoint_left.mp core.hubsDisjoint h v.property
  change pair.val = core.ownerPair v.val at hOwner
  rw [ownerPair, dite_eq_left hNonHub] at hOwner
  change rankOfNonhub rank v.val = (if pos.2 then pair.val.2 else pair.val.1) at hRank
  rw [rankOfNonhub, dite_eq_left hNonHub] at hRank
  rw [reservoirSign, dite_eq_right hNonHub, GroupedRankPairs.sign, ← hOwner]
  change (if pos.2 then (-1 : ℤ) else 1) = if (rank ⟨v.val, hNonHub⟩).val = pair.val.1 then 1 else -1
  have ha := core.providerPlan.ascending pair.val pair.property
  cases hs : pos.2
  · have hr : (rank ⟨v.val, hNonHub⟩).val = pair.val.1 := by simpa [hs] using hRank
    simp [hs, hr]
  · have hr : (rank ⟨v.val, hNonHub⟩).val = pair.val.2 := by simpa [hs] using hRank
    have hn : (rank ⟨v.val, hNonHub⟩).val ≠ pair.val.1 := by omega
    simp [hs, hn]

theorem vertexSlots_excludes_start (layout : core.ProviderLayout requests shift M starts)
    (r : requests) (side : Bool) {x : V} (hx : x ∈ starts r.val) (v : core.providers)
    (hNeighbour : v.val = x ∨ G.Adj v.val x) :
    (ProviderLayout.vertexSlots core layout v).1.1 ≠ layout.allocation.batchFor r side := by
  let pos := (ProviderLayout.vertexSlots core layout v).1
  let pair := layout.slots.pairAt pos
  have hOwner : pair.val = core.ownerPair v.val := ProviderLayout.vertexSlots_pair_owner core layout v
  have hExcluded : pair.val ∈ core.excludedPairs x := by
    rw [hOwner]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨v.property, hNeighbour⟩)
  have hAvoid := ProviderAllocation.CompleteSlots.batch_ne_of_excluded layout.allocation layout.slots r side hx pair hExcluded
  change (layout.slots.pairAt.symm (layout.slots.pairAt pos)).1 ≠ layout.allocation.batchFor r side at hAvoid
  rwa [Equiv.symm_apply_apply] at hAvoid

end ProviderLayout

theorem exists_provider_layout (requests : Finset R) (shift : R → ℕ) (M : ℕ) (starts : R → Finset V)
    {k : ℕ} (hB : 100 ≤ B) (hM : 0 < M) (hRequests : requests.card ≤ I + k)
    (hShift : ∀ r ∈ requests, shift r ≤ 2 * Q) (hStarts : ∀ r ∈ requests, (starts r).card ≤ 2)
    (hOrdinaryStarts : ∀ r ∈ requests, ∀ x ∈ starts r,
      x ∉ exceptionalParents Finset.univ core.providers O.totalParent B (I / B))
    (hMargin : 12 + 12 * k + 2 * (2 * Q / M + 1 + M) + 4 * batchCapacity B ≤ I / B) :
    Nonempty (core.ProviderLayout requests shift M starts) := by
  have hProviders := core.providerPlan_count
  have hExclude (r : R) (hr : r ∈ requests) (x : V) (hx : x ∈ starts r) :
      (core.excludedPairs x).card ≤ 2 + 16 * (I / B) / B :=
    adjacentProviderPairs_card O hTree core.providers core.ownerPair x (hOrdinaryStarts r hr x hx)
  obtain ⟨allocation⟩ := exists_provider_allocation requests shift core.providerPlan.pairs starts core.excludedPairs
    hB hM hRequests hShift hProviders.ge hStarts hExclude hMargin
  obtain ⟨slots⟩ := allocation.exists_complete_slots (m := 12 * (I / B)) (by omega) (by omega)
  exact ⟨⟨allocation, slots⟩⟩

theorem complete_core_labelled {Batch : Type*} [Fintype Batch] [DecidableEq Batch]
    (hg : g ∈ hubs) (tag : ProviderTags V Batch) (digit values : Batch → ℤ)
    (hDistinct : Set.InjOn (fun k : V ⊕ G.edgeSet =>
      ((coreEarlierSite core.providers tag core.fixed.label k).form digit).eval values)
      (keys Finset.univ (rankedEdges G g Finset.univ) : Set (V ⊕ G.edgeSet))) :
    let label := coreLabel core.providers tag core.fixed.label digit values
    label g = 0 ∧ (∀ v ∉ core.providers, label v = core.fixed.label v) ∧
      Set.InjOn (keyValue label) (keys Finset.univ (rankedEdges G g Finset.univ) : Set (V ⊕ G.edgeSet)) := by
  classical
  let used : Finset V := Finset.univ \ core.providers
  let label := coreLabel core.providers tag core.fixed.label digit values
  have hRoot : g ∉ core.providers := fun hp => Finset.disjoint_left.mp core.hubsDisjoint hg hp
  have hUsed : g ∈ used := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hRoot⟩
  have hDisj : Disjoint used core.providers := Finset.sdiff_disjoint
  have hInd (u) (hu : u ∈ core.providers) (v) (hv : v ∈ core.providers) : ¬G.Adj u v :=
    core.independent u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)
  have hAll : used ∪ core.providers = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ _)
  have hFixed (v : V) (hv : v ∉ core.providers) : label v = core.fixed.label v := by simp [label, coreLabel, hv]
  refine ⟨(hFixed g hRoot).trans core.fixed.zero, hFixed, ?_⟩
  intro k hk l hl he
  have hValue (s : V ⊕ G.edgeSet) (hs : s ∈ keys Finset.univ (rankedEdges G g Finset.univ)) :
      ((coreEarlierSite core.providers tag core.fixed.label s).form digit).eval values = keyValue label s :=
    coreEarlierSite_eval core.fixed hUsed hDisj hInd tag digit values s (hAll.symm ▸ hs)
  exact hDistinct hk hl ((hValue k hk).trans (he.trans (hValue l hl).symm))

end ReservoirCoreSetup

end HarmoniousTrees.Compact
