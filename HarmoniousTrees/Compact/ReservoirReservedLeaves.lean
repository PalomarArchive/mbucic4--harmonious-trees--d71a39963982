module

public import HarmoniousTrees.Compact.ReservoirRequestSeed

@[expose] public section

/-! The first B leaves at each provider are kept out of every ordinary
child match, and remain available for the digit and extension demands. -/

namespace HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] [DecidableEq Leaf] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)

noncomputable def reservedAt (v : V) : Finset Leaf :=
  if v ∈ core.providers then ((available v).toList.take B).toFinset else ∅

theorem reservedAt_subset (v : V) : reservedAt core (available := available) v ⊆ available v := by
  intro w h
  by_cases hv : v ∈ core.providers
  · rw [reservedAt, if_pos hv] at h
    exact Finset.mem_toList.mp ((List.take_sublist _ _).subset (List.mem_toFinset.mp h))
  · simpa [reservedAt, hv] using h

theorem reservedAt_card (hLeaves : ∀ v ∈ candidates, 4 * B ≤ (available v).card) (v : core.providers) :
    (reservedAt core (available := available) v.val).card = B := by
  have hEnough := hLeaves v.val (core.marked v.val (Finset.mem_insert_of_mem v.property)).1
  have hList := Finset.nodup_toList (available v.val)
  have hTake : B ≤ (available v.val).toList.length := by simpa using (show B ≤ (available v.val).card by omega)
  rw [reservedAt, if_pos v.property, List.toFinset_card_of_nodup ((List.take_sublist _ _).nodup hList),
    List.length_take, Nat.min_eq_left hTake]

theorem matched_leaf_available (owner : Leaf → V) (hOwner : ∀ u w, w ∈ available u → owner w = u)
    (m : MatchedChildren {v : V // v ≠ g} Leaf) (hm : m ∈ matched core seed)
    (w : Leaf) (hW : m.left = .inr w ∨ m.right = .inr w) : w ∈ available (owner w) := by
  obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hm
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have hAt (i : ℕ) (hi : Sum.inr w ∈ (rankedCoreChildLists O available rank i).afterReserve (core.pairReserve p)) :
      w ∈ available (owner w) := by
    obtain ⟨hr, hw⟩ := packed_leaf_parent O available rank i (core.pairReserve p) w hi
    have hAvail := Finset.mem_toList.mp ((List.drop_sublist _ _).subset hw)
    exact (hOwner _ w hAvail).symm ▸ hAvail
  rcases hW with hl | hr
  · rw [MatchedChildren.left_classify] at hl
    have hLeft := (seed.packing p).left_perm.mem_iff.mp (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) hq))
    rw [hl] at hLeft
    exact hAt p.val.1 hLeft
  · rw [MatchedChildren.right_classify] at hr
    have hRight := (seed.packing p).right_perm.mem_iff.mp (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.snd) hq))
    rw [hr] at hRight
    exact hAt p.val.2 hRight

theorem matched_leaf_not_reserved (owner : Leaf → V)
    (hOwner : ∀ u w, w ∈ available u → owner w = u)
    (m : MatchedChildren {v : V // v ≠ g} Leaf) (hm : m ∈ matched core seed)
    (w : Leaf) (hW : m.left = .inr w ∨ m.right = .inr w) : w ∉ reservedAt core (available := available) (owner w) := by
  classical
  by_cases ho : owner w ∈ core.providers
  · obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hm
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hLeft := (seed.packing p).left_perm.mem_iff.mp (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) hq))
    have hRight := (seed.packing p).right_perm.mem_iff.mp (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.snd) hq))
    have hDrop (i : ℕ) (hs : Sum.inr w ∈ (rankedCoreChildLists O available rank i).afterReserve (core.pairReserve p)) :
        ∃ hi : i ∈ Rank I, owner w = (rank.symm ⟨i, hi⟩).val ∧
          w ∈ (available (owner w)).toList.drop (core.pairReserve p) := by
      obtain ⟨hi, hw⟩ := packed_leaf_parent O available rank i (core.pairReserve p) w hs
      have h := hOwner _ w (Finset.mem_toList.mp ((List.drop_sublist _ _).subset hw))
      exact ⟨hi, h, h.symm ▸ hw⟩
    have hClass (i : ℕ) (hi : i ∈ Rank I) (he : owner w = (rank.symm ⟨i, hi⟩).val) : i ∈ core.partition.classes none := by
      simpa only [Equiv.apply_symm_apply] using (core.partition.providerClass (rank.symm ⟨i, hi⟩)).mpr (he ▸ ho)
    have hResult : p.val.1 ∈ core.partition.classes none ∧ w ∈ (available (owner w)).toList.drop (core.pairReserve p) := by
      rcases hW with h | h
      · rw [MatchedChildren.left_classify] at h
        rw [h] at hLeft
        obtain ⟨hi, he, hw⟩ := hDrop p.val.1 hLeft
        exact ⟨hClass p.val.1 hi he, hw⟩
      · rw [MatchedChildren.right_classify] at h
        rw [h] at hRight
        obtain ⟨hi, he, hw⟩ := hDrop p.val.2 hRight
        let r : Rank I := ⟨p.val.2, hi⟩
        have hOwn : core.partition.grouped.owner r = p :=
          (core.partition.grouped.owner_eq_iff r p).mpr (Or.inr rfl)
        have hFirst := (core.partition.owner_first_providerClass r).mpr (hClass p.val.2 hi he)
        rw [hOwn] at hFirst
        exact ⟨hFirst, hw⟩
    have hReserve : core.pairReserve p = B := if_pos hResult.1
    rw [hReserve] at hResult
    rw [reservedAt, if_pos ho]
    intro hTake
    have hn := List.nodup_append.mp ((List.take_append_drop B (available (owner w)).toList).symm ▸ Finset.nodup_toList _)
    exact hn.2.2 w (List.mem_toFinset.mp hTake) w hResult.2 rfl
  · simp [reservedAt, ho]

end HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed
