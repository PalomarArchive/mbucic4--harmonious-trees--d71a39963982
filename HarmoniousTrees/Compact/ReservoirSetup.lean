module

public import HarmoniousTrees.Compact.GraphExclusions
public import HarmoniousTrees.Compact.InitialCore

@[expose] public section

/-! Select the providers in the actual tree and label every constant core vertex. -/

namespace HarmoniousTrees.Compact

open RankedAffine GroupedRankPairs

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}

noncomputable def rankOfNonhub {hubs : Finset V} {I : ℕ} (rank : {v : V // v ∉ hubs} ≃ Rank I) (v : V) : ℕ :=
  if h : v ∉ hubs then (rank ⟨v, h⟩).val else 0

structure ReservoirCoreSetup (O : RootedOrientation G g) (hTree : G.IsTree)
    (hubs candidates : Finset V) (hubLabel : V → ℤ) (Q : ℤ) (I B : ℕ)
    (rank : {v : V // v ∉ hubs} ≃ Rank I) where
  high : V
  providers : Finset V
  highNotProvider : high ∉ providers
  highNonhub : high ∉ hubs
  hubsDisjoint : Disjoint hubs providers
  providerCount : providers.card = 48 * (I / B)
  marked : ∀ v ∈ insert high providers, v ∈ candidates ∧ I / B < rankOfNonhub rank v ∧ G.degree v ≤ B
  independent : ∀ u ∈ insert high providers, ∀ v ∈ insert high providers, ¬G.Adj u v
  partition : CoreRankPartition G hubs providers
    ((exceptionalParents Finset.univ providers O.totalParent B (I / B)).image O.totalParent) high I rank
  fewExceptions : partition.exceptions.card ≤ 3 * B + 1
  fixed : RankedPartial g (O.childOfEdge hTree) hubs (Finset.univ \ providers) ∅
  highValue : fixed.label high = Q
  hubValues : ∀ v ∈ hubs, fixed.label v = hubLabel v
  fixedSmall : ∀ v ∉ providers, v ≠ high → |10 * fixed.label v| ≤ Q
  magnitude : partition.grouped.pairs → ℤ
  magnitudeBound : ∀ pair ∈ partition.ordinaryPairs (rank ⟨high, highNonhub⟩),
    1 ≤ magnitude pair ∧ magnitude pair ≤ (ordinaryMagnitudeBound hubs.card 0 * pair.val.1 : ℕ)
  ordinaryValues : ∀ v : {v : V // v ∉ hubs},
    partition.grouped.owner (rank v) ∈ partition.ordinaryPairs (rank ⟨high, highNonhub⟩) →
    fixed.label v.val = reservoirSign partition.grouped hubs rank v.val * magnitude (partition.grouped.owner (rank v))

theorem exists_reservoir_core_setup (O : RootedOrientation G g) (hTree : G.IsTree)
    (hubs candidates : Finset V) (hubLabel : V → ℤ) (hg : g ∈ hubs) (hZero : hubLabel g = 0)
    (hHubInj : Set.InjOn (keyValue hubLabel) (keys hubs (rankedEdges G g hubs) : Set (V ⊕ G.edgeSet)))
    {I B k : ℕ} (rank : {v : V // v ∉ hubs} ≃ Rank I)
    (hCoreCard : Fintype.card V ≤ I + k) (hB : 0 < B) (hLarge : 4 + 2 * k ≤ I / B)
    (hCandidateCount : 100 * (I / B) ≤ candidates.card) (hCandidateDisjoint : Disjoint hubs candidates)
    (Q : ℤ) (hQ : 0 < Q) (hHubSmall : ∀ v ∈ hubs, |10 * hubLabel v| ≤ Q)
    (hScale : (10 * (ordinaryMagnitudeBound hubs.card 0 * I) : ℕ) ≤ Q) :
    Nonempty (ReservoirCoreSetup O hTree hubs candidates hubLabel Q I B rank) := by
  classical
  have hNoHub (v : V) (hv : v ∈ candidates) : v ∉ hubs := fun h => Finset.disjoint_left.mp hCandidateDisjoint h hv
  have hRankInj : Set.InjOn (rankOfNonhub rank) (candidates : Set V) := by
    intro v hv w hw he
    simp only [rankOfNonhub, dite_eq_left (hNoHub v hv), dite_eq_left (hNoHub w hw)] at he
    exact congrArg Subtype.val (rank.injective (Subtype.ext he))
  have hRankPos (v : V) (hv : v ∈ candidates) : 0 < rankOfNonhub rank v := by
    rw [rankOfNonhub, dite_eq_left (hNoHub v hv)]
    exact (Finset.mem_Icc.mp (rank ⟨v, hNoHub v hv⟩).property).1
  obtain ⟨q, providers, hFresh, hCount, hMarked, hIndependent⟩ := exists_marked_providers hTree.isAcyclic
    candidates (rankOfNonhub rank) hCoreCard hB hLarge hCandidateCount hRankInj hRankPos
  have hNoHubQ := hNoHub q ((hMarked q (Finset.mem_insert_self _ _)).1)
  have hProviderDisj : Disjoint hubs providers := Finset.disjoint_left.mpr
    (fun v hv hp => hNoHub v ((hMarked v (Finset.mem_insert_of_mem hp)).1) hv)
  let exc := exceptionalParents Finset.univ providers O.totalParent B (I / B)
  let forced := exc.image O.totalParent
  have hForced : forced.card ≤ 3 * B := Finset.card_image_le.trans
    (exceptionalParents_card Finset.univ providers O.totalParent hB hCount.le)
  obtain ⟨part⟩ := exists_core_rank_partition (G := G) (providers := providers) (forced := forced) (q := q)
    hTree.isAcyclic rank (fun u hu v hv => hIndependent u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv))
  let initial : RankedPartial g (O.childOfEdge hTree) hubs hubs ∅ :=
    RankedPartial.prescribe g (O.childOfEdge hTree) hubs ∅ hubLabel hZero hHubInj
  obtain ⟨fixed, magnitude, hValue, hHubs, hSmall, hMagnitude, hOrdinary⟩ := exists_fixed_reservoir_core part
    hTree.isAcyclic (O.childOfEdge_mem hTree) hg hNoHubQ hFresh hProviderDisj Q hQ initial hHubSmall hScale
  exact ⟨⟨q, providers, hFresh, hNoHubQ, hProviderDisj, hCount, hMarked, hIndependent,
    part, part.exceptionCount.trans (Nat.add_le_add_right hForced _), fixed, hValue, hHubs,
    hSmall, magnitude, hMagnitude, hOrdinary⟩⟩

namespace ReservoirCoreSetup

variable {O : RootedOrientation G g} {hTree : G.IsTree} {hubs candidates : Finset V}
variable {hubLabel : V → ℤ} {Q : ℤ} {I B : ℕ} {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel Q I B rank)

theorem exceptional_not_marked (hg : g ∈ hubs) :
    Disjoint (exceptionalParents Finset.univ core.providers O.totalParent B (I / B))
      (insert core.high core.providers) := by
  refine exceptionalParents_disjoint_marked Finset.univ (insert core.high core.providers) core.providers id O.totalParent
    B (I / B) (fun p hp => Finset.mem_insert_of_mem hp) ?_ core.independent
  intro p hp
  have hNotRoot : p ≠ g := fun he => (Finset.disjoint_left.mp core.hubsDisjoint hg) (he ▸ hp)
  rw [RootedOrientation.totalParent, dite_eq_left hNotRoot]
  exact O.adjacent ⟨p, hNotRoot⟩

theorem exceptional_child_parent_single (v : {u : V // u ≠ g})
    (hExc : v.val ∈ exceptionalParents Finset.univ core.providers O.totalParent B (I / B))
    (hOrdinary : O.parent v ∉ hubs) (hNoProvider : O.parent v ∉ core.providers) :
    (core.partition.grouped.owner (rank ⟨O.parent v, hOrdinary⟩)).val.2 = I + 1 := by
  let p : {u : V // u ∉ hubs} := ⟨O.parent v, hOrdinary⟩
  have hForced : p.val ∈ (exceptionalParents Finset.univ core.providers O.totalParent B (I / B)).image O.totalParent := by
    have he : O.totalParent v.val = p.val := by simp [RootedOrientation.totalParent, v.property, p]
    exact he ▸ Finset.mem_image_of_mem _ hExc
  have hEx : (rank p).val ∈ core.partition.exceptions := (core.partition.forcedSingles p).mpr
    ⟨hNoProvider, Or.inr hForced⟩
  let group := core.partition.grouped.owner (rank p)
  have hFirst : group.val.1 = (rank p).val :=
    (core.partition.owner_first_eq_exception (rank p) (rank p) hEx).mpr rfl
  exact core.partition.exception_pair_tail group (hFirst.symm ▸ hEx)

theorem fixed_pair_opposite (p : core.partition.grouped.pairs) (hOrdinary : p.val.1 ∉ core.partition.classes none)
    (hSecond : p.val.2 ∈ Finset.Icc 1 I) :
    let u := rank.symm (⟨p.val.1, core.partition.grouped.first_rank_mem p⟩ : Rank I)
    let v := rank.symm (⟨p.val.2, hSecond⟩ : Rank I)
    core.fixed.label v.val = -core.fixed.label u.val := by
  let P := core.partition.grouped
  let qRank := rank ⟨core.high, core.highNonhub⟩
  let u := rank.symm (⟨p.val.1, P.first_rank_mem p⟩ : Rank I)
  let v := rank.symm (⟨p.val.2, hSecond⟩ : Rank I)
  have hRankU : p.val.1 = (rank u).val := by simp [u]
  have hRankV : p.val.2 = (rank v).val := by simp [v]
  have hOwnerU : P.owner (rank u) = p := (P.owner_eq_iff (rank u) p).mpr (Or.inl hRankU)
  have hOwnerV : P.owner (rank v) = p := (P.owner_eq_iff (rank v) p).mpr (Or.inr hRankV)
  have hHigh : qRank.val ∈ core.partition.exceptions :=
    (core.partition.forcedSingles ⟨core.high, core.highNonhub⟩).mpr ⟨core.highNotProvider, Or.inl rfl⟩
  have hExclusion : rank u ≠ qRank := by
    intro he
    have hRank : p.val.1 = qRank.val := hRankU.trans (congrArg (fun a : Rank I => a.val) he)
    have hTail := core.partition.exception_pair_tail p (hRank.symm ▸ hHigh)
    have hBound := (Finset.mem_Icc.mp hSecond).2
    omega
  have hActive : p ∈ core.partition.ordinaryPairs qRank := hOwnerU ▸
    (core.partition.mem_ordinaryPairs qRank hHigh (rank u)).mpr ⟨hRankU ▸ hOrdinary, hExclusion⟩
  have hu := core.ordinaryValues u (hOwnerU.symm ▸ hActive)
  have hv := core.ordinaryValues v (hOwnerV.symm ▸ hActive)
  have hSignU : reservoirSign P hubs rank u.val = 1 := by
    simp only [reservoirSign, dite_eq_right u.property]
    exact P.sign_first (rank u) p hRankU
  have hSignV : reservoirSign P hubs rank v.val = -1 := by
    simp only [reservoirSign, dite_eq_right v.property]
    exact P.sign_second (rank v) p hRankV
  change core.fixed.label v.val = -core.fixed.label u.val
  rw [hu, hv, hSignU, hSignV, hOwnerU, hOwnerV, one_mul, neg_one_mul]

theorem fixed_first_positive (hQ : 0 < Q) (p : core.partition.grouped.pairs)
    (hOrdinary : p.val.1 ∉ core.partition.classes none) :
    0 < core.fixed.label (rank.symm (⟨p.val.1, core.partition.grouped.first_rank_mem p⟩ : Rank I)).val := by
  let P := core.partition.grouped
  let u := rank.symm (⟨p.val.1, P.first_rank_mem p⟩ : Rank I)
  let qRank := rank ⟨core.high, core.highNonhub⟩
  change 0 < core.fixed.label u.val
  by_cases hHigh : u.val = core.high
  · rw [hHigh, core.highValue]
    exact hQ
  · have hRankU : p.val.1 = (rank u).val := by simp [u]
    have hOwnerU : P.owner (rank u) = p := (P.owner_eq_iff (rank u) p).mpr (Or.inl hRankU)
    have hHighRank : qRank.val ∈ core.partition.exceptions :=
      (core.partition.forcedSingles ⟨core.high, core.highNonhub⟩).mpr ⟨core.highNotProvider, Or.inl rfl⟩
    have hActive : P.owner (rank u) ∈ core.partition.ordinaryPairs qRank :=
      (core.partition.mem_ordinaryPairs qRank hHighRank (rank u)).mpr
        ⟨hRankU ▸ hOrdinary, fun h => hHigh (congrArg Subtype.val (rank.injective h))⟩
    have hMag := (core.magnitudeBound p (hOwnerU ▸ hActive)).1
    rw [core.ordinaryValues u hActive, reservoirSign, dite_eq_right u.property,
      P.sign_first (rank u) p hRankU, hOwnerU, one_mul]
    omega

end ReservoirCoreSetup

end HarmoniousTrees.Compact
