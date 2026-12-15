module

public import HarmoniousTrees.Compact.ReservoirReservedLeaves

@[expose] public section

/-! Restore the provider reserves to the child packing's exact leaf
inventory, keeping each immediate, paired, and unmatched occurrence. -/

namespace HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs
open scoped List

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)

private theorem filter_leaf_afterReserve {C L : Type*} (c : CoreChildLists C L) (reserve : ℕ) :
    (c.afterReserve reserve).filterMap MatchedChildren.leafVertex = c.leafChildren.drop reserve := by
  simp only [CoreChildLists.afterReserve, List.filterMap_append, ← List.map_drop, List.filterMap_map,
    MatchedChildren.leafVertex, Function.comp_def, Sum.elim_inl, Sum.elim_inr, List.filterMap_none,
    List.filterMap_some, List.nil_append]

theorem group_leaf_inventory (p : core.partition.grouped.pairs) :
    let left := (rankedCoreChildLists O available rank p.val.1).leafChildren
    let right := (rankedCoreChildLists O available rank p.val.2).leafChildren
    let reserve := core.pairReserve p
    let pack := seed.packing p
    let pairs := pack.pairs.map MatchedChildren.classify
    let matched := pairs.flatMap (fun m => m.directLeaves ++ m.cycleLeaves)
    let rest := pack.leftRest.filterMap MatchedChildren.leafVertex ++ pack.rightRest.filterMap MatchedChildren.leafVertex
    ((matched ++ rest) ++ (left.take reserve ++ right.take reserve)).Perm (left ++ right) := by
  intro left right reserve pack pairs matched rest
  have hp := MatchedChildren.leaf_inventory pack
  have hUsed : (matched ++ rest).Perm (left.drop reserve ++ right.drop reserve) := by
    simpa only [pairs, matched, rest, List.append_assoc, List.filterMap_append, filter_leaf_afterReserve, left, right] using hp
  refine (hUsed.append_right _).trans ?_
  have hSwap : (left.drop reserve ++ right.drop reserve ++ (left.take reserve ++ right.take reserve)).Perm
      ((left.take reserve ++ left.drop reserve) ++ (right.take reserve ++ right.drop reserve)) := by
    calc
      _ ~ (left.take reserve ++ right.take reserve) ++ (left.drop reserve ++ right.drop reserve) := List.perm_append_comm
      _ ~ (left.take reserve ++ left.drop reserve) ++ (right.take reserve ++ right.drop reserve) := by
        simpa only [List.append_assoc] using (List.perm_append_comm_assoc (right.take reserve) (left.drop reserve)
          (right.drop reserve)).append_left (left.take reserve)
  simpa only [List.take_append_drop] using hSwap

theorem grouped_leaf_inventory :
    let groups := core.partition.grouped.pairs.attach.toList
    let leaves (i : ℕ) := (rankedCoreChildLists O available rank i).leafChildren
    let byGroup := fun p : core.partition.grouped.pairs =>
      let pack := seed.packing p
      let pairs := pack.pairs.map MatchedChildren.classify
      let chosen := pairs.flatMap (fun m => m.directLeaves ++ m.cycleLeaves)
      let rest := pack.leftRest.filterMap MatchedChildren.leafVertex ++ pack.rightRest.filterMap MatchedChildren.leafVertex
      (chosen ++ rest) ++ ((leaves p.val.1).take (core.pairReserve p) ++ (leaves p.val.2).take (core.pairReserve p))
    (groups.flatMap byGroup).Perm ((Finset.Icc 1 I : Finset ℕ).toList.flatMap leaves) := by
  intro groups leaves byGroup
  have hOne : (groups.flatMap byGroup).Perm (groups.flatMap (fun p => leaves p.val.1 ++ leaves p.val.2)) := by
    apply List.Perm.flatMap_left
    exact fun p _ => group_leaf_inventory core seed p
  have hGroups : (groups.map Subtype.val).Perm core.partition.grouped.pairs.toList := by
    refine (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map Subtype.val_injective) (Finset.nodup_toList _)).mpr ?_
    intro p
    simp [groups]
  have hTail : leaves (I + 1) = [] := by
    have h : I + 1 ∉ (Finset.Icc 1 I : Finset ℕ) := fun h => by have := (Finset.mem_Icc.mp h).2; omega
    simp only [leaves, rankedCoreChildLists, dite_eq_right h]
  refine hOne.trans ?_
  have hByValue := hGroups.flatMap_right (fun p : ℕ × ℕ => leaves p.1 ++ leaves p.2)
  rw [List.flatMap_map] at hByValue
  exact hByValue.trans (core.partition.grouped.realEnds_flatMap leaves hTail)

theorem nonhub_leaf_lists_nodup (owner : Leaf → V) (hOwner : ∀ u w, w ∈ available u → owner w = u) :
    ((Finset.Icc 1 I : Finset ℕ).toList.flatMap (fun i => (rankedCoreChildLists O available rank i).leafChildren)).Nodup := by
  classical
  let ranks := (Finset.Icc 1 I : Finset ℕ).toList
  let leaves (i : ℕ) := (rankedCoreChildLists O available rank i).leafChildren
  have hList (i : ℕ) (hi : i ∈ ranks) : leaves i = (available (rank.symm ⟨i, Finset.mem_toList.mp hi⟩).val).toList := by
    unfold leaves rankedCoreChildLists
    rw [dite_eq_left (Finset.mem_toList.mp hi)]
  apply List.nodup_flatMap.mpr
  refine ⟨?_, ?_⟩
  · intro i hi
    change (leaves i).Nodup
    rw [hList i hi]
    exact Finset.nodup_toList _
  · apply (Finset.nodup_toList (Finset.Icc 1 I : Finset ℕ)).imp_of_mem
    intro i j hi hj hne
    apply List.disjoint_left.mpr
    intro w h₁ h₂
    change w ∈ leaves i at h₁
    change w ∈ leaves j at h₂
    rw [hList i hi] at h₁
    rw [hList j hj] at h₂
    have h := (hOwner _ w (Finset.mem_toList.mp h₁)).symm.trans (hOwner _ w (Finset.mem_toList.mp h₂))
    exact hne (congrArg Subtype.val (rank.symm.injective (Subtype.ext h)))

theorem matched_leaf_lists_nodup (owner : Leaf → V) (hOwner : ∀ u w, w ∈ available u → owner w = u) :
    ((matched core seed).flatMap MatchedChildren.directLeaves ++ (matched core seed).flatMap MatchedChildren.cycleLeaves).Nodup := by
  classical
  let groups := core.partition.grouped.pairs.attach.toList
  let matchedBy := fun p : core.partition.grouped.pairs => (seed.packing p).pairs.map MatchedChildren.classify
  let role (m : MatchedChildren {v : V // v ≠ g} Leaf) := m.directLeaves ++ m.cycleLeaves
  let raw (p : core.partition.grouped.pairs) :=
    let pack := seed.packing p
    let left := (rankedCoreChildLists O available rank p.val.1).leafChildren
    let right := (rankedCoreChildLists O available rank p.val.2).leafChildren
    let r := core.pairReserve p
    (matchedBy p).flatMap role ++ (pack.leftRest.filterMap MatchedChildren.leafVertex ++ pack.rightRest.filterMap MatchedChildren.leafVertex) ++
      (left.take r ++ right.take r)
  have hRaw : (groups.flatMap raw).Nodup := (grouped_leaf_inventory core seed).nodup_iff.mpr (nonhub_leaf_lists_nodup owner hOwner)
  have hOnly : ((matched core seed).flatMap role) <+ groups.flatMap raw := by
    change ((groups.flatMap matchedBy).flatMap role) <+ _
    rw [List.flatMap_assoc]
    apply List.Sublist.flatMap_right
    intro p _
    exact (List.sublist_append_left _ _).trans (List.sublist_append_left _ _)
  exact (List.flatMap_append_perm (matched core seed) MatchedChildren.directLeaves MatchedChildren.cycleLeaves).nodup_iff.mpr
    (hOnly.nodup hRaw)

theorem ranked_reserve_inventory [DecidableEq Leaf] (owner : Leaf → V) (hOwner : ∀ u w, w ∈ available u → owner w = u) :
    let groups := core.partition.grouped.pairs.attach.toList
    let leaves (i : ℕ) := (rankedCoreChildLists O available rank i).leafChildren
    (groups.flatMap (fun p => (leaves p.val.1).take (core.pairReserve p) ++ (leaves p.val.2).take (core.pairReserve p))).Perm
      ((Finset.univ : Finset core.providers).toList.flatMap (fun v => (reservedAt core (available := available) v.val).toList)) := by
  classical
  intro groups leaves
  let reserves (i : ℕ) := (leaves i).take (if i ∈ core.partition.classes none then B else 0)
  have hSentinel : leaves (I + 1) = [] := by
    have hn : I + 1 ∉ (Finset.Icc 1 I : Finset ℕ) := fun h => by have := (Finset.mem_Icc.mp h).2; omega
    simp only [leaves, rankedCoreChildLists, dite_eq_right hn]
  have hLocal (p : core.partition.grouped.pairs) : (leaves p.val.2).take (core.pairReserve p) = reserves p.val.2 := by
    by_cases hr : p.val.2 ∈ (Finset.Icc 1 I : Finset ℕ)
    · let r : Rank I := ⟨p.val.2, hr⟩
      have hOwn := (core.partition.grouped.owner_eq_iff r p).mpr (Or.inr rfl)
      have hg := core.partition.owner_first_providerClass r
      rw [hOwn] at hg
      change (leaves p.val.2).take (if p.val.1 ∈ core.partition.classes none then B else 0) = reserves p.val.2
      simp only [reserves, hg, r]
    · have hRank := core.partition.grouped.rankBounds p.val p.property
      have hTail : p.val.2 = I + 1 := by
        have hToo : ¬(1 ≤ p.val.2 ∧ p.val.2 ≤ I) := by simpa using hr
        omega
      simp [reserves, hTail, hSentinel]
  have hp : (groups.flatMap (fun p => (leaves p.val.1).take (core.pairReserve p) ++ (leaves p.val.2).take (core.pairReserve p))).Perm
      (groups.flatMap (fun p => reserves p.val.1 ++ reserves p.val.2)) := by
    exact List.Perm.flatMap_left _ (fun p _ => List.Perm.of_eq (by rw [hLocal p]; rfl))
  have hGroups : (groups.map Subtype.val).Perm core.partition.grouped.pairs.toList := by
    refine (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map Subtype.val_injective) (Finset.nodup_toList _)).mpr ?_
    intro p
    simp only [groups, Finset.mem_toList, List.mem_map, Finset.mem_attach, true_and]
    exact ⟨fun ⟨v, hv⟩ => hv ▸ v.property, fun hp => ⟨⟨p, hp⟩, rfl⟩⟩
  have hByValue := hGroups.flatMap_right (fun p : ℕ × ℕ => reserves p.1 ++ reserves p.2)
  rw [List.flatMap_map] at hByValue
  have hAll := core.partition.grouped.realEnds_flatMap reserves (by simp [reserves, hSentinel])
  refine hp.trans (hByValue.trans (hAll.trans ?_))
  let ranks := (Finset.Icc 1 I : Finset ℕ).toList
  have hRankNo : (ranks.flatMap reserves).Nodup := by
    have hSub : (ranks.flatMap reserves) <+ ranks.flatMap leaves :=
      List.Sublist.flatMap_right _ (fun _ _ => List.take_sublist _ _)
    exact hSub.nodup (nonhub_leaf_lists_nodup owner hOwner)
  have hProviderNo : ((Finset.univ : Finset core.providers).toList.flatMap
      (fun v => (reservedAt core (available := available) v.val).toList)).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun _ _ => Finset.nodup_toList _, ?_⟩
    apply (Finset.nodup_toList (Finset.univ : Finset core.providers)).imp
    intro v w hNe
    apply List.disjoint_left.mpr
    intro x hv hw
    have he := (hOwner _ _ (reservedAt_subset core _ (Finset.mem_toList.mp hv))).symm.trans
      (hOwner _ _ (reservedAt_subset core _ (Finset.mem_toList.mp hw)))
    exact hNe (Subtype.ext he)
  have hAt (i : ℕ) (hi : i ∈ Rank I) (w : Leaf) :
      w ∈ reserves i ↔ w ∈ reservedAt core (available := available) (rank.symm ⟨i, hi⟩).val := by
    let v := rank.symm (⟨i, hi⟩ : Rank I)
    have hv : (rank v).val = i := by simp [v]
    have hClass : i ∈ core.partition.classes none ↔ v.val ∈ core.providers := by
      simpa only [hv] using core.partition.providerClass v
    simp only [reserves, leaves, rankedCoreChildLists, dite_eq_left hi, reservedAt]
    change w ∈ (available v.val).toList.take (if i ∈ core.partition.classes none then B else 0) ↔
      w ∈ (if v.val ∈ core.providers then ((available v.val).toList.take B).toFinset else ∅)
    by_cases h : v.val ∈ core.providers
    · rw [if_pos (hClass.mpr h), if_pos h]
      exact List.mem_toFinset.symm
    · rw [if_neg (fun h' => h (hClass.mp h')), if_neg h]
      simp
  apply (List.perm_ext_iff_of_nodup hRankNo hProviderNo).mpr
  intro w
  constructor
  · intro hw
    obtain ⟨i, hi, hIn⟩ := List.mem_flatMap.mp hw
    let r : Rank I := ⟨i, Finset.mem_toList.mp hi⟩
    let v := rank.symm r
    have hr := (hAt i r.property w).mp hIn
    have hv : v.val ∈ core.providers := by
      by_contra h
      change w ∈ reservedAt core (available := available) v.val at hr
      rw [reservedAt, if_neg h] at hr
      exact Finset.notMem_empty w hr
    exact List.mem_flatMap.mpr ⟨⟨v.val, hv⟩, Finset.mem_toList.mpr (Finset.mem_univ _), Finset.mem_toList.mpr hr⟩
  · intro hw
    obtain ⟨v, _, hIn⟩ := List.mem_flatMap.mp hw
    have hv : v.val ∉ hubs := fun h => Finset.disjoint_left.mp core.hubsDisjoint h v.property
    let r := rank ⟨v.val, hv⟩
    have hz : (rank.symm r).val = v.val := by simp [r]
    refine List.mem_flatMap.mpr ⟨r.val, Finset.mem_toList.mpr r.property, (hAt _ r.property _).mpr ?_⟩
    exact hz.symm ▸ Finset.mem_toList.mp hIn

theorem separated_nonhub_leaf_inventory [DecidableEq Leaf] (owner : Leaf → V)
    (hOwner : ∀ u w, w ∈ available u → owner w = u) :
    let groups := core.partition.grouped.pairs.attach.toList
    let leaves (i : ℕ) := (rankedCoreChildLists O available rank i).leafChildren
    let direct := (matched core seed).flatMap MatchedChildren.directLeaves
    let cycles := (matched core seed).flatMap MatchedChildren.cycleLeaves
    let rest := groups.flatMap (fun p => (seed.packing p).leftRest.filterMap MatchedChildren.leafVertex ++
      (seed.packing p).rightRest.filterMap MatchedChildren.leafVertex)
    let reserves := (Finset.univ : Finset core.providers).toList.flatMap (fun v => (reservedAt core (available := available) v.val).toList)
    ((Finset.Icc 1 I : Finset ℕ).toList.flatMap leaves).Perm (direct ++ cycles ++ rest ++ reserves) := by
  intro groups leaves direct cycles rest reserves
  let pick (p : core.partition.grouped.pairs) :=
    ((seed.packing p).pairs.map MatchedChildren.classify).flatMap (fun m => m.directLeaves ++ m.cycleLeaves)
  let left (p : core.partition.grouped.pairs) := (seed.packing p).leftRest.filterMap MatchedChildren.leafVertex ++
    (seed.packing p).rightRest.filterMap MatchedChildren.leafVertex
  let reserve (p : core.partition.grouped.pairs) := (leaves p.val.1).take (core.pairReserve p) ++
    (leaves p.val.2).take (core.pairReserve p)
  have h := (grouped_leaf_inventory core seed).symm
  change (_ : List Leaf).Perm (groups.flatMap (fun p => (pick p ++ left p) ++ reserve p)) at h
  have hOne := (List.flatMap_append_perm groups (fun p => pick p ++ left p) reserve).symm
  have hTwo := (List.flatMap_append_perm groups pick left).symm.append_right (groups.flatMap reserve)
  have hPick : (groups.flatMap pick).Perm (direct ++ cycles) := by
    change (groups.flatMap pick).Perm ((matched core seed).flatMap MatchedChildren.directLeaves ++
      (matched core seed).flatMap MatchedChildren.cycleLeaves)
    simpa only [matched, pick, groups, List.flatMap_assoc] using
      (List.flatMap_append_perm (matched core seed) MatchedChildren.directLeaves MatchedChildren.cycleLeaves).symm
  exact h.trans (hOne.trans (hTwo.trans ((hPick.append_right rest).append (ranked_reserve_inventory core owner hOwner))))

end HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed
