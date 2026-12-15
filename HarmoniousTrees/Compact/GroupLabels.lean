module

public import HarmoniousTrees.Compact.GraphReturnPath
public import HarmoniousTrees.Compact.GraphChildPacking

@[expose] public section

/-! Read the actual evaluated core labels in rank-pair order. Each real pair
has opposite labels and all magnitudes satisfy the same linear rank bound. -/

namespace HarmoniousTrees.Compact.ReservoirCoreSetup.ProviderLayout

open GroupedRankPairs
open scoped BigOperators

variable {V R : Type*} [Fintype V] [DecidableEq V] [DecidableEq R]
variable {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {requests : Finset R} {shift : R → ℕ} {M : ℕ} {starts : R → Finset V}
variable (layout : core.ProviderLayout requests shift M starts)

theorem integerLabel_providers_neg (values : Batch core layout → ℤ) (u v : core.providers) (huv : u ≠ v)
    (hOwner : core.ownerPair u.val = core.ownerPair v.val) :
    integerLabel core layout values v.val = -integerLabel core layout values u.val := by
  let p := vertexSlots core layout u
  let q := vertexSlots core layout v
  have hP := vertexSlots_pair_owner core layout u
  have hQ := vertexSlots_pair_owner core layout v
  have hEq : p.1 = q.1 := layout.slots.pairAt.injective (Subtype.ext (hP.trans (hOwner.trans hQ.symm)))
  have hNe : p.2 ≠ q.2 := fun h => huv ((vertexSlots core layout).injective (Prod.ext hEq h))
  simp only [integerLabel, dite_eq_left u.property, dite_eq_left v.property]
  change (if q.2 then (-1 : ℤ) else 1) * (values q.1.1 - if q.1.2 then layout.allocation.batchDigit q.1.1 else 0) =
    -((if p.2 then (-1 : ℤ) else 1) * (values p.1.1 - if p.1.2 then layout.allocation.batchDigit p.1.1 else 0))
  rw [hEq]
  cases hp : p.2 <;> cases hq : q.2 <;> simp_all [hp, hq]

theorem group_labels (values : Batch core layout → ℤ) (hB : 0 < B) (hM : 0 < M) (hMQ : M ≤ Q)
    (hShift : ∀ r ∈ requests, shift r ≤ 2 * Q) (hValues : ∀ b, values b ∈ Set.Icc (8 * (Q : ℤ)) (9 * (Q : ℤ)))
    {K : ℕ} (hScale : Q = K * I) (p : core.partition.grouped.pairs) :
    let first := rank.symm (⟨p.val.1, core.partition.grouped.first_rank_mem p⟩ : Rank I)
    let value := integerLabel core layout values first.val
    0 < value ∧ value ≤ (max (ordinaryMagnitudeBound hubs.card 0) (13 * K * B) * p.val.1 : ℕ) ∧
      ∀ hp : p.val.2 ∈ Finset.Icc 1 I,
        integerLabel core layout values (rank.symm (⟨p.val.2, hp⟩ : Rank I)).val = -value := by
  classical
  let P := core.partition.grouped
  let u := rank.symm (⟨p.val.1, P.first_rank_mem p⟩ : Rank I)
  let qRank := rank ⟨core.high, core.highNonhub⟩
  let value := integerLabel core layout values u.val
  let C := max (ordinaryMagnitudeBound hubs.card 0) (13 * K * B)
  change 0 < value ∧ value ≤ (C * p.val.1 : ℕ) ∧ ∀ hp : p.val.2 ∈ Finset.Icc 1 I,
    integerLabel core layout values (rank.symm (⟨p.val.2, hp⟩ : Rank I)).val = -value
  have hu : (rank u).val = p.val.1 := by simp [u]
  have hUOwn : P.owner (rank u) = p := (P.owner_eq_iff (rank u) p).mpr (Or.inl hu.symm)
  have hUSign : reservoirSign P hubs rank u.val = 1 := by
    rw [reservoirSign, dite_eq_right u.property, GroupedRankPairs.sign, hUOwn, hu]
    simp
  have hSecond (hp : p.val.2 ∈ Finset.Icc 1 I) :
      let v := rank.symm (⟨p.val.2, hp⟩ : Rank I)
      P.owner (rank v) = p ∧ reservoirSign P hubs rank v.val = -1 := by
    let v := rank.symm (⟨p.val.2, hp⟩ : Rank I)
    have hv : (rank v).val = p.val.2 := by simp [v]
    have hOwner : P.owner (rank v) = p := (P.owner_eq_iff (rank v) p).mpr (Or.inr hv.symm)
    refine ⟨hOwner, ?_⟩
    rw [reservoirSign, dite_eq_right v.property, GroupedRankPairs.sign, hOwner, hv]
    simp [((P.rankBounds p.val p.property).2.1.ne).symm]
  have hLargeRank (hMark : u.val ∈ insert core.high core.providers) : value ≤ (C * p.val.1 : ℕ) := by
    have hAt := (core.marked u.val hMark).2.1
    rw [rankOfNonhub, dite_eq_left u.property, hu] at hAt
    have hAbs := (abs_le.mp (integerLabel_abs_le core layout values hM hMQ hShift hValues u.val)).2
    have hCast : 13 * (Q : ℤ) = ((13 * (K * I) : ℕ) : ℤ) := by exact_mod_cast congrArg (fun n : ℕ => 13 * n) hScale
    have hMag : value ≤ (13 * (K * I) : ℕ) := hAbs.trans_eq hCast
    exact (marked_magnitude_from_rank hB hAt hMag).trans
      (Int.ofNat_le.mpr (Nat.mul_le_mul_right _ (le_max_right _ _)))
  by_cases hProvider : p.val.1 ∈ core.partition.classes none
  · have hU : u.val ∈ core.providers := (core.partition.providerClass u).mp (hu.symm ▸ hProvider)
    let pos := vertexSlots core layout ⟨u.val, hU⟩
    have hSigned : (if pos.2 then (-1 : ℤ) else 1) = 1 :=
      (vertexSlots_sign core layout ⟨u.val, hU⟩).trans hUSign
    have hQ : 0 < (Q : ℤ) := by omega
    have hMag := provider_magnitude_range hQ (layout.allocation.batchDigit_interval hM hMQ hShift pos.1.1)
      (hValues pos.1.1) pos.1.2
    have hPositive : 0 < value := by
      rw [show value = integerLabel core layout values u.val from rfl, integerLabel, dite_eq_left hU]
      change 0 < (if pos.2 then (-1 : ℤ) else 1) * _
      rw [hSigned, one_mul]
      exact (by omega : 0 < 2 * (Q : ℤ)).trans_le hMag.1
    refine ⟨hPositive, hLargeRank (Finset.mem_insert_of_mem hU), fun hp => ?_⟩
    let v := rank.symm (⟨p.val.2, hp⟩ : Rank I)
    have hv : (rank v).val = p.val.2 := by simp [v]
    have hVClass := core.partition.providerPair_second core.hubsDisjoint
      (by rw [core.providerCount]; omega) p hProvider
    have hV : v.val ∈ core.providers := (core.partition.providerClass v).mp (hv.symm ▸ hVClass)
    have hDiff : (⟨u.val, hU⟩ : core.providers) ≠ ⟨v.val, hV⟩ := by
      intro h
      have hUV : u = v := Subtype.ext (congrArg (fun z : core.providers => z.val) h)
      have he := hu.symm.trans ((congrArg (fun w : {v : V // v ∉ hubs} => (rank w).val) hUV).trans hv)
      exact (P.rankBounds p.val p.property).2.1.ne he
    have hPair : core.ownerPair u.val = core.ownerPair v.val := by
      rw [ownerPair, ownerPair, dite_eq_left u.property, dite_eq_left v.property]
      exact congrArg Subtype.val (hUOwn.trans (hSecond hp).1.symm)
    exact integerLabel_providers_neg core layout values ⟨u.val, hU⟩ ⟨v.val, hV⟩ hDiff hPair
  · have hU : u.val ∉ core.providers := fun h => hProvider (hu ▸ (core.partition.providerClass u).mpr h)
    by_cases hHigh : u.val = core.high
    · have hValue : value = (Q : ℤ) := by
        rw [show value = integerLabel core layout values u.val from rfl, integerLabel, dite_eq_right hU, hHigh, core.highValue]
      have hEx : p.val.1 ∈ core.partition.exceptions := hu ▸
        (core.partition.forcedSingles u).mpr ⟨hU, Or.inl hHigh⟩
      have hTail := core.partition.exception_pair_tail p hEx
      refine ⟨by rw [hValue]; omega, hLargeRank (Finset.mem_insert.mpr (Or.inl hHigh)), fun hp => ?_⟩
      have hMax := (Finset.mem_Icc.mp hp).2
      omega
    · have hHighRank : qRank.val ∈ core.partition.exceptions :=
        (core.partition.forcedSingles ⟨core.high, core.highNonhub⟩).mpr ⟨core.highNotProvider, Or.inl rfl⟩
      have hActive : p ∈ core.partition.ordinaryPairs qRank := by
        rw [← hUOwn, core.partition.mem_ordinaryPairs qRank hHighRank]
        exact ⟨hu.symm ▸ hProvider, fun h => hHigh (congrArg Subtype.val (rank.injective h))⟩
      have hValue : value = core.magnitude p := by
        simp only [value, integerLabel, dite_eq_right hU]
        rw [core.ordinaryValues u (hUOwn.symm ▸ hActive), hUSign, one_mul, hUOwn]
      have hMag := core.magnitudeBound p hActive
      refine ⟨by rw [hValue]; omega, ?_, fun hp => ?_⟩
      · rw [hValue]
        exact hMag.2.trans (Int.ofNat_le.mpr (Nat.mul_le_mul_right _ (le_max_left _ _)))
      · let v := rank.symm (⟨p.val.2, hp⟩ : Rank I)
        obtain ⟨hVOwn, hVSign⟩ := hSecond hp
        have hVA : P.owner (rank v) ∈ core.partition.ordinaryPairs qRank := hVOwn.symm ▸ hActive
        have hV : v.val ∉ core.providers := fun h => by
          have hh := (core.partition.mem_ordinaryPairs qRank hHighRank (rank v)).mp hVA
          exact hh.1 ((core.partition.providerClass v).mpr h)
        change integerLabel core layout values v.val = -value
        rw [integerLabel, dite_eq_right hV, core.ordinaryValues v hVA, hVSign, hVOwn, hValue]
        simp

noncomputable def rankMagnitude (values : Batch core layout → ℤ) (i : ℕ) : ℤ :=
  if hi : i ∈ Finset.Icc 1 I then integerLabel core layout values (rank.symm ⟨i, hi⟩).val else 0

theorem unmatched_core_children_bound {Leaf : Type*} (available : V → Finset Leaf)
    (hSorted : ∀ u v : {v : V // v ∉ hubs}, (rank u).val ≤ (rank v).val →
      (children O v.val).card + (available v.val).card ≤ (children O u.val).card + (available u.val).card)
    (plan : ∀ p : core.partition.grouped.pairs,
      ReservedChildPacking ({v : V // v ≠ g} ⊕ Leaf) (rankedCoreWeights O available rank) p.val)
    (values : Batch core layout → ℤ) (hB : 0 < B) (hM : 0 < M) (hMQ : M ≤ Q)
    (hShift : ∀ r ∈ requests, shift r ≤ 2 * Q) (hValues : ∀ b, values b ∈ Set.Icc (8 * (Q : ℤ)) (9 * (Q : ℤ)))
    {K : ℕ} (hScale : Q = K * I) :
    let shifts := core.partition.grouped.unmatchedChildrenShifts (rankedCoreWeights O available rank) plan
      (rankMagnitude core layout values)
    let C := max (ordinaryMagnitudeBound hubs.card 0) (13 * K * B)
    (∀ d ∈ shifts, 0 < d) ∧
      (shifts.sum : ℝ) ≤ ((3 + core.partition.exceptions.card : ℕ) : ℝ) * (C : ℝ) *
        ∑ r ∈ Finset.Ico 1 (I + 1), (rankedCoreWeights O available rank r : ℝ) := by
  classical
  let C := max (ordinaryMagnitudeBound hubs.card 0) (13 * K * B)
  let w := rankedCoreWeights O available rank
  let P := core.partition.grouped
  let magn := rankMagnitude core layout values
  have hSorted' := rankedCoreWeights_antitone O available rank hSorted
  have hMagnitude (p : ℕ × ℕ) (hp : p ∈ P.pairs) :
      0 < magn p.1 ∧ magn p.1 ≤ (C * p.1 : ℕ) := by
    have hLabel := group_labels core layout values hB hM hMQ hShift hValues hScale ⟨p, hp⟩
    simpa only [magn, rankMagnitude, dite_eq_left (P.first_rank_mem ⟨p, hp⟩), C] using
      And.intro hLabel.1 hLabel.2.1
  refine ⟨P.unmatchedChildrenShifts_pos w plan magn hSorted' (fun p hp => (hMagnitude p hp).1), ?_⟩
  have hBound := P.unmatchedChildrenShifts_bound w plan magn hSorted' (rankedCoreWeights_sentinel O available rank)
    (C := (C : ℝ)) (by positivity) (fun p hp => by exact_mod_cast (hMagnitude p hp).2)
  have hCard : Fintype.card (Option (Fin 2)) = 3 := by decide
  simpa only [hCard] using hBound

end HarmoniousTrees.Compact.ReservoirCoreSetup.ProviderLayout
