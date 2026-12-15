module

public import HarmoniousTrees.Compact.GroupedInventory
public import HarmoniousTrees.Compact.GraphReturnPath

@[expose] public section

/-! The unmatched ordinary children carry positive shifts. Only hub children
can need guard steps, and an exceptional correction increases its shift by Q. -/

namespace HarmoniousTrees.Compact.ReservoirCoreSetup

open GroupedRankPairs

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)

theorem right_rest_empty_of_ranked_weights (available : V → Finset Leaf)
    (plan : ∀ p : core.partition.grouped.pairs,
      ReservedChildPacking ({v : V // v ≠ g} ⊕ Leaf) (rankedCoreWeights O available rank) p.val)
    (hSort : Antitone (rankedCoreWeights O available rank)) (p : core.partition.grouped.pairs) :
    (plan p).packing.rightRest = [] := by
  have hOrder := hSort (core.partition.grouped.rankBounds p.val p.property).2.1.le
  have hL := (plan p).leftWeight
  have hR := (plan p).rightWeight
  exact (plan p).packing.nonnegative_side_only (by omega)

theorem unmatched_adjusted_shifts_allowed (available : V → Finset Leaf) (reserve : core.partition.grouped.pairs → ℕ)
    (packing : ∀ p : core.partition.grouped.pairs, ChildPacking
      ((rankedCoreChildLists O available rank p.val.1).afterReserve (reserve p))
      ((rankedCoreChildLists O available rank p.val.2).afterReserve (reserve p)))
    (hRight : ∀ p, (packing p).rightRest = []) (hg : g ∈ hubs) (hQ : 0 < Q) {guard : ℤ}
    (hGuard : 0 < guard) (hHub : ∀ u ∈ hubs, u ≠ g → -guard < core.fixed.label u) :
    let unmatched := (core.partition.grouped.pairs.attach.toList.flatMap (fun p =>
      (packing p).leftRest.filterMap MatchedChildren.coreVertex ++ (packing p).rightRest.filterMap MatchedChildren.coreVertex)) ++
        hubChildrenAway O hubs
    let exc := exceptionalParents Finset.univ core.providers O.totalParent B (I / B)
    (∀ v ∈ unmatched, O.parent v ∉ core.providers ∧ O.parent v ≠ g) →
    ∀ v ∈ unmatched, AllowedShift guard (ProviderLayout.childDisplacement core v (decide (v.val ∈ exc))) := by
  classical
  intro unmatched exc hParents v hv
  obtain ⟨hParent, hAway⟩ := hParents v hv
  let flag := decide (v.val ∈ exc)
  have hDv := ProviderLayout.fixed_parent_displacement core hg hQ v hParent hAway flag
  refine ⟨hDv.1, ?_⟩
  by_cases hFlag : flag = true
  · exact (by omega : -guard < 0).trans (hDv.2.2 hFlag)
  · have hFlag₀ : flag = false := (Bool.eq_false_or_eq_true flag).resolve_left hFlag
    change -guard < adjustedShift (Q : ℤ) (core.fixed.label (O.parent v), flag)
    rw [hFlag₀]
    simp only [adjustedShift, Bool.false_eq_true, ite_false, add_zero]
    rcases List.mem_append.mp hv with hRest | hHubChild
    · obtain ⟨p, _, hIn⟩ := List.mem_flatMap.mp hRest
      have hLeft : v ∈ (packing p).leftRest.filterMap MatchedChildren.coreVertex := by simpa [hRight p] using hIn
      have hMem : Sum.inl v ∈ (packing p).leftRest := by
        obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp hLeft
        cases a with
        | inl x => exact (congrArg Sum.inl (Option.some.inj he)) ▸ ha
        | inr _ => cases he
      have hSide := (packing p).left_perm.mem_iff.mp (List.mem_append_right _ hMem)
      obtain ⟨hi, hEq⟩ := packed_core_parent O available rank p.val.1 (reserve p) v hSide
      let u := rank.symm (⟨p.val.1, hi⟩ : Rank I)
      have hRank : (rank u).val = p.val.1 := by simp [u]
      have hOrdinary : p.val.1 ∉ core.partition.classes none := fun h =>
        hParent (hEq.symm ▸ (core.partition.providerClass u).mp (hRank.symm ▸ h))
      have hPos := core.fixed_first_positive (show 0 < (Q : ℤ) by exact_mod_cast hQ) p hOrdinary
      exact (by omega : -guard < 0).trans (hEq.symm ▸ hPos)
    · have hIn : O.parent v ∈ hubs := (Finset.mem_filter.mp (Finset.mem_toList.mp hHubChild)).2.1
      exact hHub _ hIn hAway

end HarmoniousTrees.Compact.ReservoirCoreSetup
