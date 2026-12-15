module

public import HarmoniousTrees.Compact.RankPartition
public import HarmoniousTrees.Compact.OrdinaryCore
public import HarmoniousTrees.Compact.LargeCoreLabel

@[expose] public section

/-! Label the actual rooted core, excluding only the variable providers. -/

namespace HarmoniousTrees.Compact

open RankedAffine GroupedRankPairs

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]

private theorem castUsed_label {g : V} {child : G.edgeSet → V} {hubs used after : Finset V}
    {forbidden : Finset ℤ} (h : used = after) (p : RankedPartial g child hubs used forbidden) :
    (h ▸ p : RankedPartial g child hubs after forbidden).label = p.label := by
  subst after
  rfl

theorem exists_fixed_reservoir_core {g q : V} {child : G.edgeSet → V} {hubs providers forced : Finset V}
    {I : ℕ} {rank : {v : V // v ∉ hubs} ≃ Rank I} (part : CoreRankPartition G hubs providers forced q I rank)
    (hForest : G.IsAcyclic) (hChild : ∀ e, child e ∈ e.val) (hg : g ∈ hubs)
    (hQNoHub : q ∉ hubs) (hQNoProvider : q ∉ providers) (hProviderDisj : Disjoint hubs providers)
    (Q : ℤ) (hQ : 0 < Q) (initial : RankedPartial g child hubs hubs ∅)
    (hHubSmall : ∀ v ∈ hubs, |10 * initial.label v| ≤ Q)
    (hScale : (10 * (ordinaryMagnitudeBound hubs.card 0 * I) : ℕ) ≤ Q) :
    let active := part.ordinaryPairs (rank ⟨q, hQNoHub⟩)
    ∃ (fixed : RankedPartial g child hubs (Finset.univ \ providers) ∅) (magnitudes : part.grouped.pairs → ℤ),
      fixed.label q = Q ∧ (∀ v ∈ hubs, fixed.label v = initial.label v) ∧
      (∀ v ∉ providers, v ≠ q → |10 * fixed.label v| ≤ Q) ∧
      (∀ pair ∈ active, 1 ≤ magnitudes pair ∧
        magnitudes pair ≤ (ordinaryMagnitudeBound hubs.card 0 * pair.val.1 : ℕ)) ∧
      (∀ v : {v : V // v ∉ hubs}, part.grouped.owner (rank v) ∈ active →
        fixed.label v.val = reservoirSign part.grouped hubs rank v.val * magnitudes (part.grouped.owner (rank v))) := by
  classical
  let qRank := rank ⟨q, hQNoHub⟩
  let active := part.ordinaryPairs qRank
  have hSpecialRank : qRank.val ∈ part.exceptions :=
    (part.forcedSingles ⟨q, hQNoHub⟩).mpr ⟨hQNoProvider, Or.inl rfl⟩
  have hActive (v : {v : V // v ∉ hubs}) : part.grouped.owner (rank v) ∈ active ↔ v.val ∉ providers ∧ v.val ≠ q := by
    rw [part.mem_ordinaryPairs qRank hSpecialRank, part.providerClass]
    refine and_congr_right (fun _ => ?_)
    exact ⟨fun hn he => hn (congrArg rank (Subtype.ext he)),
      fun hn he => hn (congrArg Subtype.val (rank.injective he))⟩
  let used := (Finset.univ \ providers).erase q
  have hUsed : vertexBatches (reservoirGroup part.grouped hubs rank)
      (active.image (Sum.inl : part.grouped.pairs → part.grouped.pairs ⊕ hubs)) hubs = used := by
    ext v
    by_cases hv : v ∈ hubs
    · have hVNoProvider : v ∉ providers := fun h => Finset.disjoint_left.mp hProviderDisj hv h
      have hVNe : v ≠ q := fun he => hQNoHub (he ▸ hv)
      simp [vertexBatches, used, hv, hVNe, hVNoProvider]
    · let p := part.grouped.owner (rank ⟨v, hv⟩)
      have hGroup : reservoirGroup part.grouped hubs rank v = Sum.inl p := by simp [reservoirGroup, hv, p]
      have hImage : Sum.inl p ∈ active.image (Sum.inl : part.grouped.pairs → part.grouped.pairs ⊕ hubs) ↔ p ∈ active := by
        constructor
        · intro h
          obtain ⟨u, hu, he⟩ := Finset.mem_image.mp h
          exact Sum.inl.inj he ▸ hu
        · exact Finset.mem_image_of_mem _
      simp only [vertexBatches, used, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, Finset.mem_sdiff, hv, false_or, hGroup, hImage, p, hActive ⟨v, hv⟩]
      exact and_comm
  obtain ⟨ordinary, magnitudes, hHub, hMag, hLabel⟩ := exists_ordinary_core_labels hForest hg hChild initial
    part.grouped rank rank.injective part.independent active
  have hSmall : ∀ v ∈ vertexBatches (reservoirGroup part.grouped hubs rank)
      (active.image (Sum.inl : part.grouped.pairs → part.grouped.pairs ⊕ hubs)) hubs,
      |10 * ordinary.label v| ≤ Q := by
    intro v hv
    by_cases hh : v ∈ hubs
    · rw [hHub v hh]
      exact hHubSmall v hh
    · rw [hUsed] at hv
      have hm : part.grouped.owner (rank ⟨v, hh⟩) ∈ active := (hActive ⟨v, hh⟩).mpr
        ⟨(Finset.mem_sdiff.mp (Finset.mem_erase.mp hv).2).2, (Finset.mem_erase.mp hv).1⟩
      have hB := hMag _ hm
      have hRank := (Finset.mem_Icc.mp (part.grouped.first_rank_mem (part.grouped.owner (rank ⟨v, hh⟩)))).2
      have hUpper := (hB.2).trans (Int.ofNat_le.mpr (Nat.mul_le_mul_left _ hRank))
      have hUpper10 := (Int.mul_le_mul_of_nonneg_left hUpper (by decide : 0 ≤ (10 : ℤ))).trans
        (show 10 * ((ordinaryMagnitudeBound hubs.card 0 * I : ℕ) : ℤ) ≤ Q by exact_mod_cast hScale)
      rw [hLabel ⟨v, hh⟩ hm, abs_mul, abs_mul]
      have hSign := part.grouped.sign_unit (rank ⟨v, hh⟩)
      have hAbs : |reservoirSign part.grouped hubs rank v| = 1 := by
        simp only [reservoirSign, dite_eq_right hh]
        rcases hSign with h | h <;> simp [h]
      simpa [hAbs, abs_of_nonneg (show 0 ≤ magnitudes (part.grouped.owner (rank ⟨v, hh⟩)) by omega)] using hUpper10
  have hOldRoot : g ∈ vertexBatches (reservoirGroup part.grouped hubs rank)
      (active.image (Sum.inl : part.grouped.pairs → part.grouped.pairs ⊕ hubs)) hubs := by
    exact Finset.mem_union_left _ hg
  have hQFresh : q ∉ vertexBatches (reservoirGroup part.grouped hubs rank)
      (active.image (Sum.inl : part.grouped.pairs → part.grouped.pairs ⊕ hubs)) hubs := by
    rw [hUsed]
    exact Finset.notMem_erase _ _
  obtain ⟨fixed, hAtQ, hKeeps⟩ := insert_large_core_label ordinary hOldRoot hQFresh Q hQ hSmall hChild
  have hAfter : insert q (vertexBatches (reservoirGroup part.grouped hubs rank)
      (active.image (Sum.inl : part.grouped.pairs → part.grouped.pairs ⊕ hubs)) hubs) = Finset.univ \ providers := by
    rw [hUsed]
    exact Finset.insert_erase (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hQNoProvider⟩)
  let value : RankedPartial g child hubs (Finset.univ \ providers) ∅ := hAfter ▸ fixed
  have hValue (v : V) : value.label v = fixed.label v := congrFun (castUsed_label hAfter fixed) v
  have hOld (v : V) (hp : v ∉ providers) (hq : v ≠ q) :
      v ∈ vertexBatches (reservoirGroup part.grouped hubs rank)
        (active.image (Sum.inl : part.grouped.pairs → part.grouped.pairs ⊕ hubs)) hubs := by
    rw [hUsed]
    exact Finset.mem_erase.mpr ⟨hq, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp⟩⟩
  refine ⟨value, magnitudes, (hValue q).trans hAtQ, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact ((hValue v).trans (hKeeps v (Finset.mem_union_left _ hv))).trans (hHub v hv)
  · intro v hp hh
    rw [hValue, hKeeps v (hOld v hp hh)]
    exact hSmall v (hOld v hp hh)
  · simpa only [Finset.card_empty] using hMag
  · intro v hv
    obtain ⟨hp, hq⟩ := (hActive v).mp hv
    exact ((hValue v.val).trans (hKeeps v.val (hOld v.val hp hq))).trans (hLabel v hv)

end HarmoniousTrees.Compact
