module

public import HarmoniousTrees.Compact.GraphChildPacking
public import HarmoniousTrees.Compact.ReturnRequests
public import HarmoniousTrees.Compact.WeightedGroups
public import HarmoniousTrees.Compact.CoreInventory
public import HarmoniousTrees.Compact.ReservoirSetup

@[expose] public section

/-! Every core edge at a nonhub parent is present once in the grouped child
inventory. Its child is matched with a core vertex, matched with a leaf, or
left to the auxiliary walk. -/

namespace HarmoniousTrees.Compact

open GroupedRankPairs

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {g : V}
variable {hubs providers forced : Finset V} {q : V} {I : ℕ} {rank : {v : V // v ∉ hubs} ≃ Rank I}

private theorem afterReserve_filterMap_core {C L : Type*} (lists : CoreChildLists C L) (reserve : ℕ) :
    (lists.afterReserve reserve).filterMap MatchedChildren.coreVertex = lists.coreChildren := by
  simp [CoreChildLists.afterReserve, MatchedChildren.coreVertex, List.filterMap_map, Function.comp_def]
  intro a ha
  obtain ⟨w, _, hw⟩ := List.mem_map.mp ((List.drop_sublist reserve _).subset ha)
  cases hw

private theorem flatMap_ranked_core_children (O : RootedOrientation G g) (available : V → Finset Leaf)
    (rank : {v : V // v ∉ hubs} ≃ Rank I) :
    ((Finset.Icc 1 I : Finset ℕ).toList.flatMap (fun r => (rankedCoreChildLists O available rank r).coreChildren)).Perm
      ((Finset.univ.filter (fun w : {v : V // v ≠ g} => O.parent w ∉ hubs)).toList) := by
  classical
  let ranks := (Finset.Icc 1 I : Finset ℕ).toList
  let byRank (i : ℕ) := (rankedCoreChildLists O available rank i).coreChildren
  let target := (Finset.univ.filter (fun w : {v : V // v ≠ g} => O.parent w ∉ hubs)).toList
  have hList (i : ℕ) (hi : i ∈ ranks) : byRank i = (children O (rank.symm ⟨i, Finset.mem_toList.mp hi⟩).val).toList := by
    unfold byRank rankedCoreChildLists
    rw [dif_pos (Finset.mem_toList.mp hi)]
  have hMember (i : ℕ) (hi : i ∈ ranks) (w : {v : V // v ≠ g}) :
      w ∈ byRank i ↔ O.parent w = (rank.symm ⟨i, Finset.mem_toList.mp hi⟩).val := by
    rw [hList i hi]
    simp [children]
  have hNodup : (ranks.flatMap byRank).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun i hi => by rw [hList i hi]; exact Finset.nodup_toList _, ?_⟩
    apply (Finset.nodup_toList (Finset.Icc 1 I : Finset ℕ)).imp_of_mem
    intro i j hi hj hn
    apply List.disjoint_left.mpr
    intro w hw hjw
    let r : Rank I := ⟨i, Finset.mem_toList.mp hi⟩
    let s : Rank I := ⟨j, Finset.mem_toList.mp hj⟩
    have hv : (rank.symm r).val = (rank.symm s).val := ((hMember i hi w).mp hw).symm.trans ((hMember j hj w).mp hjw)
    exact hn (congrArg (fun a : Rank I => a.val) (rank.symm.injective (Subtype.ext hv)))
  apply (List.perm_ext_iff_of_nodup hNodup (Finset.nodup_toList _)).mpr
  intro w
  change w ∈ ranks.flatMap byRank ↔ w ∈ target
  simp only [List.mem_flatMap, target, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, hw⟩
    rw [(hMember i hi w).mp hw]
    exact (rank.symm ⟨i, Finset.mem_toList.mp hi⟩).property
  · intro h
    let r := rank ⟨O.parent w, h⟩
    have hr : r.val ∈ ranks := Finset.mem_toList.mpr r.property
    refine ⟨r.val, hr, (hMember r.val hr w).mpr ?_⟩
    exact (congrArg (fun a : {v : V // v ∉ hubs} => a.val) (rank.symm_apply_apply ⟨O.parent w, h⟩)).symm

theorem grouped_core_child_inventory (O : RootedOrientation G g) (available : V → Finset Leaf)
    (part : CoreRankPartition G hubs providers forced q I rank)
    (reserve : part.grouped.pairs → ℕ)
    (packing : ∀ p : part.grouped.pairs, ChildPacking
      ((rankedCoreChildLists O available rank p.val.1).afterReserve (reserve p))
      ((rankedCoreChildLists O available rank p.val.2).afterReserve (reserve p))) :
    (part.grouped.pairs.attach.toList.flatMap (fun p =>
        ((packing p).pairs.map MatchedChildren.classify).flatMap MatchedChildren.coreVertices ++
          (packing p).leftRest.filterMap MatchedChildren.coreVertex ++
          (packing p).rightRest.filterMap MatchedChildren.coreVertex)).Perm
      ((Finset.univ.filter (fun w : {v : V // v ≠ g} => O.parent w ∉ hubs)).toList) := by
  classical
  let childLists (r : ℕ) := (rankedCoreChildLists O available rank r).coreChildren
  have hPack : (part.grouped.pairs.attach.toList.flatMap (fun p =>
        ((packing p).pairs.map MatchedChildren.classify).flatMap MatchedChildren.coreVertices ++
          (packing p).leftRest.filterMap MatchedChildren.coreVertex ++
          (packing p).rightRest.filterMap MatchedChildren.coreVertex)).Perm
      (part.grouped.pairs.attach.toList.flatMap (fun p => childLists p.val.1 ++ childLists p.val.2)) := by
    apply List.Perm.flatMap_left
    intro p hp
    simpa only [List.filterMap_append, afterReserve_filterMap_core, childLists] using MatchedChildren.core_inventory (packing p)
  have hAttach : (part.grouped.pairs.attach.toList.map Subtype.val).Perm part.grouped.pairs.toList := by
    refine (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map Subtype.val_injective) (Finset.nodup_toList _)).mpr ?_
    intro p
    simp only [Finset.mem_toList, List.mem_map, Finset.mem_attach, true_and]
    exact ⟨fun ⟨x, hx⟩ => hx ▸ x.property, fun hx => ⟨⟨p, hx⟩, rfl⟩⟩
  have hDropAttach : (part.grouped.pairs.attach.toList.flatMap (fun p => childLists p.val.1 ++ childLists p.val.2)).Perm
      (part.grouped.pairs.toList.flatMap (fun p => childLists p.1 ++ childLists p.2)) := by
    simpa only [List.flatMap_map, Function.comp_def] using hAttach.flatMap_right (fun p : ℕ × ℕ => childLists p.1 ++ childLists p.2)
  have hLast : childLists (I + 1) = [] := by simp [childLists, rankedCoreChildLists]
  exact hPack.trans (hDropAttach.trans
    ((part.grouped.realEnds_flatMap childLists hLast).trans (flatMap_ranked_core_children O available rank)))

noncomputable def hubChildrenAway (O : RootedOrientation G g) (hubs : Finset V) : List {v : V // v ≠ g} :=
  (Finset.univ.filter (fun w => O.parent w ∈ hubs ∧ O.parent w ≠ g)).toList

theorem nonhub_hub_children_inventory (O : RootedOrientation G g) (hubs : Finset V) (hg : g ∈ hubs) :
    (((Finset.univ.filter (fun w : {v : V // v ≠ g} => O.parent w ∉ hubs)).toList) ++ hubChildrenAway O hubs).Perm
      O.otherChildren := by
  classical
  have hNo : (((Finset.univ.filter (fun w : {v : V // v ≠ g} => O.parent w ∉ hubs)).toList) ++
      hubChildrenAway O hubs).Nodup := by
    refine List.nodup_append.mpr ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_⟩
    intro a ha b hb hEq
    subst b
    simp only [hubChildrenAway, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact ha hb.1
  refine (List.perm_ext_iff_of_nodup hNo (Finset.nodup_toList _)).mpr ?_
  intro v
  simp only [RootedOrientation.otherChildren, hubChildrenAway, List.mem_append,
    Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : O.parent v ∈ hubs
  · simp [h]
  · have hNe : O.parent v ≠ g := fun he => h (he.symm ▸ hg)
    simp [h, hNe]

theorem grouped_requests_inventory [Fintype G.edgeSet] (O : RootedOrientation G g) (hg : g ∈ hubs)
    (available : V → Finset Leaf) (part : CoreRankPartition G hubs providers forced q I rank)
    (reserve : part.grouped.pairs → ℕ)
    (packing : ∀ p : part.grouped.pairs, ChildPacking
      ((rankedCoreChildLists O available rank p.val.1).afterReserve (reserve p))
      ((rankedCoreChildLists O available rank p.val.2).afterReserve (reserve p))) :
    let matched := part.grouped.pairs.attach.toList.flatMap (fun p => (packing p).pairs.map MatchedChildren.classify)
    let unmatched := (part.grouped.pairs.attach.toList.flatMap (fun p =>
      (packing p).leftRest.filterMap MatchedChildren.coreVertex ++ (packing p).rightRest.filterMap MatchedChildren.coreVertex)) ++
        hubChildrenAway O hubs
    let requests := CoreReturnRequest.gather matched unmatched
    (requests.flatMap CoreReturnRequest.coreChildren ++ matched.flatMap CoreReturnRequest.immediate).Nodup ∧
      (requests.flatMap CoreReturnRequest.coreChildren ++ matched.flatMap CoreReturnRequest.immediate).Perm O.otherChildren ∧
      requests.length ≤ O.otherChildren.length := by
  classical
  let groups := part.grouped.pairs.attach.toList
  let matched := groups.flatMap (fun p => (packing p).pairs.map MatchedChildren.classify)
  let rest := groups.flatMap (fun p => (packing p).leftRest.filterMap MatchedChildren.coreVertex ++
    (packing p).rightRest.filterMap MatchedChildren.coreVertex)
  have hTogether : (matched.flatMap MatchedChildren.coreVertices ++ rest).Perm
      (groups.flatMap (fun p => ((packing p).pairs.map MatchedChildren.classify).flatMap MatchedChildren.coreVertices ++
        (packing p).leftRest.filterMap MatchedChildren.coreVertex ++ (packing p).rightRest.filterMap MatchedChildren.coreVertex)) := by
    simpa only [matched, rest, List.flatMap_assoc, List.append_assoc] using
      List.flatMap_append_perm groups
        (fun p => ((packing p).pairs.map MatchedChildren.classify).flatMap MatchedChildren.coreVertices)
        (fun p => (packing p).leftRest.filterMap MatchedChildren.coreVertex ++ (packing p).rightRest.filterMap MatchedChildren.coreVertex)
  have hNonhub := hTogether.trans (grouped_core_child_inventory O available part reserve packing)
  have hHub := nonhub_hub_children_inventory O hubs hg
  have hAway := (hNonhub.append_right (hubChildrenAway O hubs)).trans hHub
  refine CoreReturnRequest.gather_covers matched (rest ++ hubChildrenAway O hubs) O.otherChildren ?_ (Finset.nodup_toList _)
  simpa only [List.append_assoc] using hAway

theorem provider_children_have_immediate_return (O : RootedOrientation G g) (available : V → Finset Leaf)
    (part : CoreRankPartition G hubs providers forced q I rank) (hDisj : Disjoint hubs providers)
    (reserve : part.grouped.pairs → ℕ)
    (packing : ∀ p : part.grouped.pairs, ChildPacking
      ((rankedCoreChildLists O available rank p.val.1).afterReserve (reserve p))
      ((rankedCoreChildLists O available rank p.val.2).afterReserve (reserve p)))
    (hProvider : ∀ p : part.grouped.pairs, p.val.1 ∈ part.classes none →
      (∀ x ∈ (rankedCoreChildLists O available rank p.val.1).coreChildren,
        ∃ l : Leaf, (Sum.inl x, Sum.inr l) ∈ (packing p).pairs) ∧
      (∀ x ∈ (rankedCoreChildLists O available rank p.val.2).coreChildren,
        ∃ l : Leaf, (Sum.inr l, Sum.inl x) ∈ (packing p).pairs))
    (c : {v : V // v ≠ g}) (hParent : O.parent c ∈ providers) :
    let matched := part.grouped.pairs.attach.toList.flatMap (fun p => (packing p).pairs.map MatchedChildren.classify)
    c ∈ matched.flatMap CoreReturnRequest.immediate := by
  let u : {v : V // v ∉ hubs} := ⟨O.parent c, fun h => Finset.disjoint_left.mp hDisj h hParent⟩
  let r := rank u
  let p := part.grouped.owner r
  have hr : r.val ∈ part.classes none := (part.providerClass u).mpr hParent
  have hp : p.val.1 ∈ part.classes none := (part.owner_first_providerClass r).mpr hr
  have hCore (i : ℕ) (he : i = r.val) : c ∈ (rankedCoreChildLists O available rank i).coreChildren := by
    subst i
    apply (rankedCoreChildLists_core_mem O available rank r c).mpr
    change O.parent c = (rank.symm (rank u)).val
    simp [u]
  have hMatched : ∃ p' ∈ (packing p).pairs, c ∈ CoreReturnRequest.immediate (MatchedChildren.classify p') := by
    rcases part.grouped.owner_contains r with h | h
    · obtain ⟨l, hPair⟩ := (hProvider p hp).1 c (hCore _ h)
      exact ⟨(Sum.inl c, Sum.inr l), hPair, List.mem_cons_self ..⟩
    · obtain ⟨l, hPair⟩ := (hProvider p hp).2 c (hCore _ h)
      exact ⟨(Sum.inr l, Sum.inl c), hPair, List.mem_cons_self ..⟩
  obtain ⟨p', hp', hi⟩ := hMatched
  exact List.mem_flatMap.mpr ⟨MatchedChildren.classify p',
    List.mem_flatMap.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_attach _ _), List.mem_map_of_mem hp'⟩, hi⟩

theorem requested_core_child_has_fixed_parent (O : RootedOrientation G g) (hg : g ∈ hubs)
    (available : V → Finset Leaf) (part : CoreRankPartition G hubs providers forced q I rank)
    (hDisj : Disjoint hubs providers) (reserve : part.grouped.pairs → ℕ)
    (packing : ∀ p : part.grouped.pairs, ChildPacking
      ((rankedCoreChildLists O available rank p.val.1).afterReserve (reserve p))
      ((rankedCoreChildLists O available rank p.val.2).afterReserve (reserve p)))
    (hProvider : ∀ p : part.grouped.pairs, p.val.1 ∈ part.classes none →
      (∀ x ∈ (rankedCoreChildLists O available rank p.val.1).coreChildren,
        ∃ l : Leaf, (Sum.inl x, Sum.inr l) ∈ (packing p).pairs) ∧
      (∀ x ∈ (rankedCoreChildLists O available rank p.val.2).coreChildren,
        ∃ l : Leaf, (Sum.inr l, Sum.inl x) ∈ (packing p).pairs)) :
    let matched := part.grouped.pairs.attach.toList.flatMap (fun p => (packing p).pairs.map MatchedChildren.classify)
    let unmatched := (part.grouped.pairs.attach.toList.flatMap (fun p =>
      (packing p).leftRest.filterMap MatchedChildren.coreVertex ++ (packing p).rightRest.filterMap MatchedChildren.coreVertex)) ++
        hubChildrenAway O hubs
    ∀ c ∈ (CoreReturnRequest.gather matched unmatched).flatMap CoreReturnRequest.coreChildren,
      O.parent c ∉ providers ∧ O.parent c ≠ g := by
  intro matched unmatched c hc
  obtain ⟨hNo, hInventory, _⟩ := grouped_requests_inventory O hg available part reserve packing
  have hAway := hInventory.mem_iff.mp (List.mem_append_left _ hc)
  refine ⟨fun h => ?_, by simpa [RootedOrientation.otherChildren] using hAway⟩
  exact (List.nodup_append.mp hNo).2.2 c hc c
    (provider_children_have_immediate_return O available part hDisj reserve packing hProvider c h) rfl

theorem matched_core_arrows_opposite {O : RootedOrientation G g} [Fintype G.edgeSet]
    {hTree : G.IsTree} {candidates : Finset V} {hubLabel : V → ℤ} {Q : ℤ} {B : ℕ}
    (core : ReservoirCoreSetup O hTree hubs candidates hubLabel Q I B rank)
    (available : V → Finset Leaf) (reserve : core.partition.grouped.pairs → ℕ)
    (packing : ∀ p : core.partition.grouped.pairs, ChildPacking
      ((rankedCoreChildLists O available rank p.val.1).afterReserve (reserve p))
      ((rankedCoreChildLists O available rank p.val.2).afterReserve (reserve p)))
    (v w : {x : V // x ≠ g})
    (hMatch : MatchedChildren.coreCore v w ∈ core.partition.grouped.pairs.attach.toList.flatMap
      (fun p => (packing p).pairs.map MatchedChildren.classify))
    (hV : O.parent v ∉ core.providers) (hW : O.parent w ∉ core.providers) :
    let exc := exceptionalParents Finset.univ core.providers O.totalParent B (I / B)
    core.fixed.label (O.parent w) = -core.fixed.label (O.parent v) ∧ v.val ∉ exc ∧ w.val ∉ exc := by
  obtain ⟨p, _, hLocal⟩ := List.mem_flatMap.mp hMatch
  obtain ⟨pair, hPair, hKind⟩ := List.mem_map.mp hLocal
  have hLeft : pair.1 = Sum.inl v := by
    have h := congrArg MatchedChildren.left hKind
    rw [MatchedChildren.left_classify] at h
    exact h
  have hRight : pair.2 = Sum.inl w := by
    have h := congrArg MatchedChildren.right hKind
    rw [MatchedChildren.right_classify] at h
    exact h
  have hVList := (packing p).left_perm.mem_iff.mp (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) hPair))
  have hWList := (packing p).right_perm.mem_iff.mp (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.snd) hPair))
  rw [hLeft] at hVList
  rw [hRight] at hWList
  obtain ⟨hFirst, hVParent⟩ := packed_core_parent O available rank p.val.1 (reserve p) v hVList
  obtain ⟨hSecond, hWParent⟩ := packed_core_parent O available rank p.val.2 (reserve p) w hWList
  let u := rank.symm (⟨p.val.1, hFirst⟩ : Rank I)
  let z := rank.symm (⟨p.val.2, hSecond⟩ : Rank I)
  have hu : (rank u).val = p.val.1 := by simp [u]
  have hz : (rank z).val = p.val.2 := by simp [z]
  have hOrdinary : p.val.1 ∉ core.partition.classes none := by
    intro h
    exact hV (hVParent.symm ▸ (core.partition.providerClass u).mp (hu.symm ▸ h))
  have hOpposite := core.fixed_pair_opposite p hOrdinary hSecond
  have hUOwn := (core.partition.grouped.owner_eq_iff (rank u) p).mpr (Or.inl hu.symm)
  have hZOwn := (core.partition.grouped.owner_eq_iff (rank z) p).mpr (Or.inr hz.symm)
  refine ⟨by rw [hVParent, hWParent]; exact hOpposite, ?_, ?_⟩
  · intro h
    have hp : O.parent v ∉ hubs := hVParent.symm ▸ u.property
    have hEq : (⟨O.parent v, hp⟩ : {x : V // x ∉ hubs}) = u := Subtype.ext hVParent
    have hTail := core.exceptional_child_parent_single v h hp hV
    rw [hEq, hUOwn] at hTail
    have hMax := (Finset.mem_Icc.mp hSecond).2
    omega
  · intro h
    have hp : O.parent w ∉ hubs := hWParent.symm ▸ z.property
    have hEq : (⟨O.parent w, hp⟩ : {x : V // x ∉ hubs}) = z := Subtype.ext hWParent
    have hTail := core.exceptional_child_parent_single w h hp hW
    rw [hEq, hZOwn] at hTail
    have hMax := (Finset.mem_Icc.mp hSecond).2
    omega

end HarmoniousTrees.Compact
