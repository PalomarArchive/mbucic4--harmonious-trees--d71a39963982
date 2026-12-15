module

public import HarmoniousTrees.Compact.ReservoirRequestSeed
public import HarmoniousTrees.Compact.GroupLabels
public import HarmoniousTrees.Compact.MatchedArrows

@[expose] public section

/-! Realize the immediate matched arrows and record the opposite shifts of
the matched terminal leaf pairs. -/

namespace HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)

theorem packed_owner_rank (owner : Leaf → V) (hOwner : ∀ u w, w ∈ available u → owner w = u)
    (i r : ℕ) (z : {v : V // v ≠ g} ⊕ Leaf)
    (hz : z ∈ (rankedCoreChildLists O available rank i).afterReserve r) :
    ∃ hi : i ∈ Rank I, Sum.elim O.parent owner z = (rank.symm ⟨i, hi⟩).val := by
  cases z with
  | inl v => exact packed_core_parent O available rank i r v hz
  | inr w =>
    obtain ⟨hi, hw⟩ := packed_leaf_parent O available rank i r w hz
    exact ⟨hi, hOwner _ w (Finset.mem_toList.mp ((List.drop_sublist _ _).subset hw))⟩

theorem matched_owner_ranks (owner : Leaf → V) (hOwner : ∀ u w, w ∈ available u → owner w = u)
    (m : MatchedChildren {v : V // v ≠ g} Leaf) (hm : m ∈ matched core seed) :
    ∃ p : core.partition.grouped.pairs, ∃ h₁ : p.val.1 ∈ Rank I, ∃ h₂ : p.val.2 ∈ Rank I,
      Sum.elim O.parent owner m.left = (rank.symm ⟨p.val.1, h₁⟩).val ∧
      Sum.elim O.parent owner m.right = (rank.symm ⟨p.val.2, h₂⟩).val := by
  classical
  obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hm
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have hLeft := (seed.packing p).left_perm.mem_iff.mp (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) hq))
  have hRight := (seed.packing p).right_perm.mem_iff.mp (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.snd) hq))
  obtain ⟨h₁, hl⟩ := packed_owner_rank owner hOwner _ _ _ hLeft
  obtain ⟨h₂, hr⟩ := packed_owner_rank owner hOwner _ _ _ hRight
  exact ⟨p, h₁, h₂, by simpa only [MatchedChildren.left_classify] using hl,
    by simpa only [MatchedChildren.right_classify] using hr⟩

theorem matched_owner_away_from_high_hubs (owner : Leaf → V) (hOwner : ∀ u w, w ∈ available u → owner w = u)
    (m : MatchedChildren {v : V // v ≠ g} Leaf) (hm : m ∈ matched core seed) :
    Sum.elim O.parent owner m.left ∉ insert core.high hubs ∧ Sum.elim O.parent owner m.right ∉ insert core.high hubs := by
  obtain ⟨p, h₁, h₂, hl, hr⟩ := matched_owner_ranks core seed owner hOwner m hm
  let qRank := rank ⟨core.high, core.highNonhub⟩
  have hExc : qRank.val ∈ core.partition.exceptions :=
    (core.partition.forcedSingles ⟨core.high, core.highNonhub⟩).mpr ⟨core.highNotProvider, Or.inl rfl⟩
  have hNo (r : Rank I) (hOwn : core.partition.grouped.owner r = p) : (rank.symm r).val ∉ insert core.high hubs := by
    intro hin
    rcases Finset.mem_insert.mp hin with h | h
    · have hqr : r = qRank := by
        have he : rank.symm r = (⟨core.high, core.highNonhub⟩ : {x : V // x ∉ hubs}) := Subtype.ext h
        exact (rank.apply_symm_apply r).symm.trans (congrArg rank he)
      have hP := (core.partition.owner_first_eq_exception r qRank hExc).mpr hqr
      rw [hOwn] at hP
      have hh := core.partition.exception_pair_tail p (hP.symm ▸ hExc)
      have hj := (Finset.mem_Icc.mp h₂).2
      omega
    · exact (rank.symm r).property h
  rw [hl, hr]
  exact ⟨hNo ⟨p.val.1, h₁⟩ ((core.partition.grouped.owner_eq_iff _ p).mpr (Or.inl rfl)),
    hNo ⟨p.val.2, h₂⟩ ((core.partition.grouped.owner_eq_iff _ p).mpr (Or.inr rfl))⟩

def integerCoreArrow (label : V → ℤ) (v : {v : V // v ≠ g}) : ℤ × ℤ :=
  (label v.val, label v.val + label (O.parent v))

theorem matched_integer_shifts {M : ℕ} (layout : RequestLayout core seed M)
    (owner : Leaf → V) (hOwner : ∀ u w, w ∈ available u → owner w = u)
    (values : Batch core layout → ℤ) (hg : g ∈ hubs) (hQ : 0 < Q) (hB : 0 < B) (hM : 0 < M) (hMQ : M ≤ Q)
    (hValues : ∀ b, values b ∈ Set.Icc (8 * (Q : ℤ)) (9 * (Q : ℤ))) {K : ℕ} (hScale : Q = K * I) :
    let label := integerLabel core layout values
    let arrow := integerCoreArrow (O := O) label
    ∀ m ∈ matched core seed,
      Sum.elim (MatchedChildren.coreArrowShift arrow) (label ∘ owner) m.left +
      Sum.elim (MatchedChildren.coreArrowShift arrow) (label ∘ owner) m.right = 0 := by
  intro label arrow m hm
  obtain ⟨p, h₁, h₂, hLeft, hRight⟩ := matched_owner_ranks core seed owner hOwner m hm
  have hGroup := group_labels core layout values hB hM hMQ
    (fun i _ => (fixed_parent_displacement core hg hQ (requests core seed)[i.val].first
      (first_parent_fixed core seed hg i).1 (first_parent_fixed core seed hg i).2 _).2.1) hValues hScale p
  have hEq (child : {v : V // v ≠ g} ⊕ Leaf) :
      Sum.elim (MatchedChildren.coreArrowShift arrow) (label ∘ owner) child = label (Sum.elim O.parent owner child) := by
    cases child <;> simp [arrow, integerCoreArrow, MatchedChildren.coreArrowShift]
  rw [hEq, hEq, hLeft, hRight]
  exact (congrArg (fun z => label (rank.symm ⟨p.val.1, h₁⟩).val + z) (hGroup.2.2 h₂)).trans (add_neg_cancel _)

theorem matched_immediate_shifts (label : V → ℤ) (owner : Leaf → V)
    (hOpposite : ∀ m ∈ matched core seed,
      Sum.elim (MatchedChildren.coreArrowShift (integerCoreArrow (O := O) label)) (label ∘ owner) m.left +
      Sum.elim (MatchedChildren.coreArrowShift (integerCoreArrow (O := O) label)) (label ∘ owner) m.right = 0) :
    (((matched core seed).flatMap (MatchedChildren.immediateRoutes (integerCoreArrow (O := O) label))).flatMap LeafRoute.arrows).map
        (fun a => a.2 - a.1) = ((matched core seed).flatMap MatchedChildren.directLeaves).map (label ∘ owner) := by
  rw [List.flatMap_assoc, List.map_flatMap, List.map_flatMap]
  exact List.flatMap_congr (fun m hm => MatchedChildren.immediateRoutes_shifts _ _ m (hOpposite m hm))

noncomputable def unmatchedNonhubChildren : List ({v : V // v ≠ g} ⊕ Leaf) :=
  core.partition.grouped.pairs.attach.toList.flatMap (fun p => (seed.packing p).leftRest ++ (seed.packing p).rightRest)

theorem unmatched_nonhub_numeric_inventory {M : ℕ} (layout : RequestLayout core seed M)
    (owner : Leaf → V) (hOwner : ∀ u w, w ∈ available u → owner w = u)
    (hSort : Antitone (rankedCoreWeights O available rank)) (values : Batch core layout → ℤ) :
    let rest := unmatchedNonhubChildren core seed
    let label := integerLabel core layout values
    rest.map (label ∘ Sum.elim O.parent owner) =
      core.partition.grouped.unmatchedChildrenShifts (rankedCoreWeights O available rank) seed.plan
        (rankMagnitude core layout values) := by
  intro rest label
  rw [show rest = unmatchedNonhubChildren core seed from rfl, unmatchedNonhubChildren, GroupedRankPairs.unmatchedChildrenShifts,
    List.map_flatMap]
  apply List.flatMap_congr
  intro p _
  have hPlan := right_rest_empty_of_ranked_weights core available seed.plan hSort p
  have hPack : (seed.packing p).rightRest = [] := (seed.agrees p).2.2.2.trans hPlan
  simp only [hPack, List.append_nil, ReservedChildPacking.unmatchedShifts, hPlan, List.map_nil]
  rw [← (seed.agrees p).2.2.1]
  apply List.map_congr_left
  intro z hz
  have hLocal := (seed.packing p).left_perm.mem_iff.mp (List.mem_append_right _ hz)
  obtain ⟨hi, hp⟩ := packed_owner_rank owner hOwner _ _ _ hLocal
  change label (Sum.elim O.parent owner z) = rankMagnitude core layout values p.val.1
  rw [hp, rankMagnitude, dite_eq_left hi]

theorem separate_child_shifts {C L : Type*} (children : List (C ⊕ L)) (c : C → ℤ) (l : L → ℤ) :
    (children.map (Sum.elim c l)).Perm
      ((children.filterMap MatchedChildren.coreVertex).map c ++ (children.filterMap MatchedChildren.leafVertex).map l) := by
  induction children with
  | nil => exact .nil
  | cons child rest ih =>
    cases child with
    | inl v =>
      change (c v :: rest.map (Sum.elim c l)).Perm
        (c v :: ((rest.filterMap MatchedChildren.coreVertex).map c ++ (rest.filterMap MatchedChildren.leafVertex).map l))
      exact ih.cons (c v)
    | inr w =>
      change (l w :: rest.map (Sum.elim c l)).Perm
        ((rest.filterMap MatchedChildren.coreVertex).map c ++ l w :: (rest.filterMap MatchedChildren.leafVertex).map l)
      exact (ih.cons (l w)).trans List.perm_middle.symm

end HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed
