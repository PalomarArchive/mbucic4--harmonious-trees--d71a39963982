module

public import HarmoniousTrees.Compact.RankPartition
public import HarmoniousTrees.Compact.RankedChildPacking
public import HarmoniousTrees.Compact.WeightRank

@[expose] public section

/-! Build the per-pair child packing from rooted core children and direct
leaves. Providers reserve `B` leaves and pair every core child with a leaf. -/

namespace HarmoniousTrees.Compact

open GroupedRankPairs

structure CoreChildLists (Core Leaf : Type*) where
  coreChildren : List Core
  leafChildren : List Leaf

namespace CoreChildLists

variable {Core Leaf : Type*}

def weight (c : CoreChildLists Core Leaf) : ℕ := c.coreChildren.length + c.leafChildren.length

def afterReserve (c : CoreChildLists Core Leaf) (B : ℕ) : List (Core ⊕ Leaf) :=
  c.coreChildren.map Sum.inl ++ (c.leafChildren.drop B).map Sum.inr

theorem afterReserve_length (c : CoreChildLists Core Leaf) {B : ℕ} (h : B ≤ c.leafChildren.length) :
    (c.afterReserve B).length + B = c.weight := by
  simp only [afterReserve, weight, List.length_append, List.length_map, List.length_drop]
  omega

theorem reserve_partition (c : CoreChildLists Core Leaf) (B : ℕ) (hNo : c.leafChildren.Nodup) :
    (c.leafChildren.take B).Nodup ∧ (c.leafChildren.drop B).Nodup ∧
      ∀ x ∈ c.leafChildren.take B, x ∉ c.leafChildren.drop B := by
  have h := List.nodup_append.mp ((List.take_append_drop B c.leafChildren).symm ▸ hNo)
  exact ⟨h.1, h.2.1, fun x hx hDrop => h.2.2 x hx x hDrop rfl⟩

theorem reserved_card [DecidableEq Leaf] (c : CoreChildLists Core Leaf) {B : ℕ}
    (hNo : c.leafChildren.Nodup) (h : B ≤ c.leafChildren.length) : (c.leafChildren.take B).toFinset.card = B := by
  rw [List.toFinset_card_of_nodup (c.reserve_partition B hNo).1, List.length_take, Nat.min_eq_left h]

end CoreChildLists

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {g : V}
variable {hubs providers forced : Finset V} {q : V} {I : ℕ} {rank : {v : V // v ∉ hubs} ≃ Rank I}

noncomputable def rankedCoreChildLists (O : RootedOrientation G g) (available : V → Finset Leaf)
    (rank : {v : V // v ∉ hubs} ≃ Rank I) (i : ℕ) : CoreChildLists {v : V // v ≠ g} Leaf :=
  if hi : i ∈ Finset.Icc 1 I then
    let parent := (rank.symm ⟨i, hi⟩).val
    ⟨(children O parent).toList, (available parent).toList⟩
  else ⟨[], []⟩

theorem rankedCoreChildLists_core_mem (O : RootedOrientation G g) (available : V → Finset Leaf)
    (rank : {v : V // v ∉ hubs} ≃ Rank I) (r : Rank I) (v : {u : V // u ≠ g}) :
    v ∈ (rankedCoreChildLists O available rank r.val).coreChildren ↔ O.parent v = (rank.symm r).val := by
  simp [rankedCoreChildLists, r.property, children]

theorem rankedCoreChildLists_leaf_mem (O : RootedOrientation G g) (available : V → Finset Leaf)
    (rank : {v : V // v ∉ hubs} ≃ Rank I) (r : Rank I) (v : Leaf) :
    v ∈ (rankedCoreChildLists O available rank r.val).leafChildren ↔ v ∈ available (rank.symm r).val := by
  simp [rankedCoreChildLists, r.property]

theorem packed_core_parent (O : RootedOrientation G g) (available : V → Finset Leaf)
    (rank : {v : V // v ∉ hubs} ≃ Rank I) (i reserve : ℕ) (v : {u : V // u ≠ g})
    (hv : Sum.inl v ∈ (rankedCoreChildLists O available rank i).afterReserve reserve) :
    ∃ hi : i ∈ Finset.Icc 1 I, O.parent v = (rank.symm (⟨i, hi⟩ : Rank I)).val := by
  by_cases hi : i ∈ Finset.Icc 1 I
  · let p := (rank.symm (⟨i, hi⟩ : Rank I)).val
    have h : Sum.inl v ∈ (children O p).toList.map (Sum.inl : _ → _ ⊕ Leaf) ++
        ((available p).toList.drop reserve).map Sum.inr := by
      simpa only [rankedCoreChildLists, dite_eq_left hi, CoreChildLists.afterReserve] using hv
    rcases List.mem_append.mp h with hCore | hLeaf
    · obtain ⟨c, hc, he⟩ := List.mem_map.mp hCore
      cases Sum.inl.inj he
      exact ⟨hi, (Finset.mem_filter.mp (Finset.mem_toList.mp hc)).2⟩
    · obtain ⟨l, _, hl⟩ := List.mem_map.mp hLeaf
      cases hl
  · simp [rankedCoreChildLists, CoreChildLists.afterReserve, hi] at hv

theorem packed_leaf_parent (O : RootedOrientation G g) (available : V → Finset Leaf)
    (rank : {v : V // v ∉ hubs} ≃ Rank I) (i reserve : ℕ) (leaf : Leaf)
    (hv : Sum.inr leaf ∈ (rankedCoreChildLists O available rank i).afterReserve reserve) :
    ∃ hi : i ∈ Finset.Icc 1 I, leaf ∈ ((available (rank.symm (⟨i, hi⟩ : Rank I)).val).toList.drop reserve) := by
  by_cases hi : i ∈ Finset.Icc 1 I
  · let p := (rank.symm (⟨i, hi⟩ : Rank I)).val
    have h : Sum.inr leaf ∈ (children O p).toList.map (Sum.inl : _ → _ ⊕ Leaf) ++
        ((available p).toList.drop reserve).map Sum.inr := by
      simpa only [rankedCoreChildLists, dite_eq_left hi, CoreChildLists.afterReserve] using hv
    rcases List.mem_append.mp h with hCore | hLeaf
    · obtain ⟨_, _, he⟩ := List.mem_map.mp hCore
      cases he
    · obtain ⟨w, hw, he⟩ := List.mem_map.mp hLeaf
      cases Sum.inr.inj he
      exact ⟨hi, hw⟩
  · simp [rankedCoreChildLists, CoreChildLists.afterReserve, hi] at hv

theorem rankedCoreChildLists_nodup (O : RootedOrientation G g) (available : V → Finset Leaf)
    (rank : {v : V // v ∉ hubs} ≃ Rank I) (i reserve : ℕ) :
    ((rankedCoreChildLists O available rank i).afterReserve reserve).Nodup := by
  by_cases h : i ∈ Finset.Icc 1 I
  · let p := (rank.symm ⟨i, h⟩).val
    have hCore := (Finset.nodup_toList (children O p)).map (f := (Sum.inl : {v : V // v ≠ g} → _ ⊕ Leaf)) Sum.inl_injective
    have hLeafDrop : ((available p).toList.drop reserve).Nodup := (Finset.nodup_toList (available p)).drop
    have hLeaf := hLeafDrop.map
      (f := (Sum.inr : Leaf → {v : V // v ≠ g} ⊕ Leaf)) Sum.inr_injective
    simp only [rankedCoreChildLists, dite_eq_left h, CoreChildLists.afterReserve]
    refine List.nodup_append.mpr ⟨hCore, hLeaf, ?_⟩
    intro a ha b hb he
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
    cases he
  · simp [rankedCoreChildLists, h, CoreChildLists.afterReserve]

/-- At rank zero use the first weight, so the nonincreasing list extends to
an antitone function on all natural numbers. The final sentinel has weight zero. -/
noncomputable def rankedCoreWeights (O : RootedOrientation G g) (available : V → Finset Leaf)
    (rank : {v : V // v ∉ hubs} ≃ Rank I) (i : ℕ) : ℕ :=
  (rankedCoreChildLists O available rank (max 1 i)).weight

theorem rankedCoreWeights_at_rank (O : RootedOrientation G g) (available : V → Finset Leaf)
    (rank : {v : V // v ∉ hubs} ≃ Rank I) {i : ℕ} (hi : 1 ≤ i) :
    rankedCoreWeights O available rank i = (rankedCoreChildLists O available rank i).weight := by
  simp [rankedCoreWeights, max_eq_right hi]

theorem rankedCoreWeights_sentinel (O : RootedOrientation G g) (available : V → Finset Leaf)
    (rank : {v : V // v ∉ hubs} ≃ Rank I) : rankedCoreWeights O available rank (I + 1) = 0 := by
  rw [rankedCoreWeights_at_rank O available rank (by omega)]
  simp [rankedCoreChildLists, CoreChildLists.weight]

theorem rankedCoreWeights_antitone (O : RootedOrientation G g) (available : V → Finset Leaf)
    (rank : {v : V // v ∉ hubs} ≃ Rank I)
    (hSorted : ∀ u v : {v : V // v ∉ hubs}, (rank u).val ≤ (rank v).val →
      (children O v.val).card + (available v.val).card ≤ (children O u.val).card + (available u.val).card) :
    Antitone (rankedCoreWeights O available rank) := by
  intro i j hij
  let x := max 1 i
  let y := max 1 j
  change (rankedCoreChildLists O available rank y).weight ≤ (rankedCoreChildLists O available rank x).weight
  have hXY : x ≤ y := max_le_max_left _ hij
  by_cases hy : y ∈ Finset.Icc 1 I
  · have hx : x ∈ Finset.Icc 1 I := Finset.mem_Icc.mpr ⟨le_max_left _ _, hXY.trans (Finset.mem_Icc.mp hy).2⟩
    let u := rank.symm (⟨x, hx⟩ : Rank I)
    let v := rank.symm (⟨y, hy⟩ : Rank I)
    have hOld : (rank u).val ≤ (rank v).val := by simpa [u, v] using hXY
    simpa [rankedCoreChildLists, CoreChildLists.weight, hx, hy, u, v] using hSorted u v hOld
  · simp [rankedCoreChildLists, CoreChildLists.weight, hy]

theorem rankedCoreChildLists_provider_bounds (O : RootedOrientation G g) (available : V → Finset Leaf)
    (part : CoreRankPartition G hubs providers forced q I rank) {B : ℕ}
    (hDegree : ∀ v ∈ providers, G.degree v ≤ B) (hLeaves : ∀ v ∈ providers, 4 * B ≤ (available v).card)
    {i : ℕ} (hi : i ∈ part.classes none) :
    let lists := rankedCoreChildLists O available rank i
    lists.coreChildren.length ≤ B ∧ 4 * B ≤ lists.leafChildren.length := by
  have hi' := part.classRange none hi
  let v := rank.symm (⟨i, hi'⟩ : Rank I)
  have hP : v.val ∈ providers := (part.providerClass v).mp (by simpa [v] using hi)
  simp only [rankedCoreChildLists, dite_eq_left hi', Finset.length_toList]
  exact ⟨(core_children_card_le_degree O v.val).trans (hDegree _ hP), hLeaves _ hP⟩

theorem exists_ranked_core_child_packing (O : RootedOrientation G g) (available : V → Finset Leaf)
    (part : CoreRankPartition G hubs providers forced q I rank) {B : ℕ}
    (hDisj : Disjoint hubs providers) (hEven : providers.card % 2 = 0)
    (hDegree : ∀ v ∈ providers, G.degree v ≤ B) (hLeaves : ∀ v ∈ providers, 4 * B ≤ (available v).card)
    (p : part.grouped.pairs) :
    let lists := rankedCoreChildLists O available rank
    let weight := rankedCoreWeights O available rank
    let reserve := if p.val.1 ∈ part.classes none then B else 0
    ∃ result : ReservedChildPacking ({v : V // v ≠ g} ⊕ Leaf) weight p.val,
      result.reserve = reserve ∧ result.left = (lists p.val.1).afterReserve reserve ∧
      result.right = (lists p.val.2).afterReserve reserve ∧
      (p.val.1 ∈ part.classes none →
        (∀ x ∈ (lists p.val.1).coreChildren, ∃ y ∈ ((lists p.val.2).leafChildren.drop reserve),
          (Sum.inl x, Sum.inr y) ∈ result.packing.pairs) ∧
        (∀ y ∈ (lists p.val.2).coreChildren, ∃ x ∈ ((lists p.val.1).leafChildren.drop reserve),
          (Sum.inr x, Sum.inl y) ∈ result.packing.pairs)) := by
  classical
  let lists := rankedCoreChildLists O available rank
  let l := lists p.val.1
  let r := lists p.val.2
  let weight := rankedCoreWeights O available rank
  have hRank := part.grouped.rankBounds p.val p.property
  have hWeightL : l.weight = weight p.val.1 := (rankedCoreWeights_at_rank O available rank hRank.1).symm
  have hWeightR : r.weight = weight p.val.2 :=
    (rankedCoreWeights_at_rank O available rank (hRank.1.trans hRank.2.1.le)).symm
  by_cases hp : p.val.1 ∈ part.classes none
  · have hp' := part.providerPair_second hDisj hEven p hp
    obtain ⟨hlC, hlL⟩ := rankedCoreChildLists_provider_bounds O available part hDegree hLeaves hp
    obtain ⟨hrC, hrL⟩ := rankedCoreChildLists_provider_bounds O available part hDegree hLeaves hp'
    change l.coreChildren.length ≤ B at hlC
    change r.coreChildren.length ≤ B at hrC
    change 4 * B ≤ l.leafChildren.length at hlL
    change 4 * B ≤ r.leafChildren.length at hrL
    let lCore : List ({v : V // v ≠ g} ⊕ Leaf) := l.coreChildren.map Sum.inl
    let rCore : List ({v : V // v ≠ g} ⊕ Leaf) := r.coreChildren.map Sum.inl
    let lLeaf : List ({v : V // v ≠ g} ⊕ Leaf) := (l.leafChildren.drop B).map Sum.inr
    let rLeaf : List ({v : V // v ≠ g} ⊕ Leaf) := (r.leafChildren.drop B).map Sum.inr
    have hl : lCore.length ≤ rLeaf.length := by simp [lCore, rLeaf]; omega
    have hr : rCore.length ≤ lLeaf.length := by simp [rCore, lLeaf]; omega
    let packed := providerChildPacking lCore lLeaf rCore rLeaf hl hr
    let result : ReservedChildPacking ({v : V // v ≠ g} ⊕ Leaf) weight p.val :=
      ⟨B, l.afterReserve B, r.afterReserve B, (l.afterReserve_length (by omega)).trans hWeightL,
        (r.afterReserve_length (by omega)).trans hWeightR, packed.packing⟩
    simp only [hp, ite_true]
    refine ⟨result, rfl, rfl, rfl, fun _ => ⟨?_, ?_⟩⟩
    · intro x hx
      obtain ⟨y, hy, hPair⟩ := packed.leftCore_paired (Sum.inl x) (List.mem_map_of_mem hx)
      obtain ⟨leaf, hLeaf, rfl⟩ := List.mem_map.mp hy
      exact ⟨leaf, hLeaf, hPair⟩
    · intro y hy
      obtain ⟨x, hx, hPair⟩ := packed.rightCore_paired (Sum.inl y) (List.mem_map_of_mem hy)
      obtain ⟨leaf, hLeaf, rfl⟩ := List.mem_map.mp hx
      exact ⟨leaf, hLeaf, hPair⟩
  · let result : ReservedChildPacking ({v : V // v ≠ g} ⊕ Leaf) weight p.val :=
      ⟨0, l.afterReserve 0, r.afterReserve 0, (l.afterReserve_length (Nat.zero_le _)).trans hWeightL,
        (r.afterReserve_length (Nat.zero_le _)).trans hWeightR, maximalChildPacking _ _⟩
    simp only [hp, ite_false]
    exact ⟨result, rfl, rfl, rfl, False.elim⟩

theorem no_core_pair_when_matched_to_leaf {Core Leaf : Type*} {left right : List (Core ⊕ Leaf)}
    (pack : ChildPacking left right) (hLeft : left.Nodup) {x y : Core}
    (hLeaf : ∃ w : Leaf, (Sum.inl x, Sum.inr w) ∈ pack.pairs) : (Sum.inl x, Sum.inl y) ∉ pack.pairs := by
  intro hBoth
  obtain ⟨w, hw⟩ := hLeaf
  have hNodup := (List.nodup_append.mp (pack.left_perm.nodup_iff.mpr hLeft)).1
  have hEq : (Sum.inl x, Sum.inr w) = (Sum.inl x, Sum.inl y) :=
    List.inj_on_of_nodup_map hNodup hw hBoth rfl
  have he : (Sum.inr w : Core ⊕ Leaf) = Sum.inl y := congrArg Prod.snd hEq
  cases he

theorem no_left_rest_when_paired {A : Type*} {left right : List A} (pack : ChildPacking left right)
    (hLeft : left.Nodup) {x y : A} (hPair : (x, y) ∈ pack.pairs) : x ∉ pack.leftRest := by
  have h := (List.nodup_append.mp (pack.left_perm.nodup_iff.mpr hLeft)).2.2
  exact fun hr => h x (List.mem_map_of_mem hPair) x hr rfl

theorem no_right_rest_when_paired {A : Type*} {left right : List A} (pack : ChildPacking left right)
    (hRight : right.Nodup) {x y : A} (hPair : (x, y) ∈ pack.pairs) : y ∉ pack.rightRest := by
  have h := (List.nodup_append.mp (pack.right_perm.nodup_iff.mpr hRight)).2.2
  exact fun hr => h y (List.mem_map_of_mem hPair) y hr rfl

theorem pairs_empty_of_right_empty {A : Type*} {left right : List A} (pack : ChildPacking left right)
    (hRight : right = []) : pack.pairs = [] := by
  have hLen := pack.right_perm.length_eq
  have hZero : right.length = 0 := congrArg List.length hRight
  simp only [List.length_append, List.length_map] at hLen
  exact List.length_eq_zero_iff.mp (by omega : pack.pairs.length = 0)

def ChildPacking.reindex {A : Type*} {left right left' right' : List A}
    (packing : ChildPacking left right) (hLeft : left = left') (hRight : right = right') : ChildPacking left' right' where
  pairs := packing.pairs
  leftRest := packing.leftRest
  rightRest := packing.rightRest
  left_perm := hLeft ▸ packing.left_perm
  right_perm := hRight ▸ packing.right_perm
  left_or_right_empty := packing.left_or_right_empty

theorem exists_core_packing_family (O : RootedOrientation G g) (available : V → Finset Leaf)
    (part : CoreRankPartition G hubs providers forced q I rank) {B : ℕ}
    (hDisj : Disjoint hubs providers) (hEven : providers.card % 2 = 0)
    (hDegree : ∀ v ∈ providers, G.degree v ≤ B) (hLeaves : ∀ v ∈ providers, 4 * B ≤ (available v).card) :
    let reserve (p : part.grouped.pairs) := if p.val.1 ∈ part.classes none then B else 0
    let childLists := rankedCoreChildLists O available rank
    ∃ plan : ∀ p : part.grouped.pairs, ReservedChildPacking ({v : V // v ≠ g} ⊕ Leaf)
        (rankedCoreWeights O available rank) p.val,
      ∃ packing : ∀ p : part.grouped.pairs, ChildPacking ((childLists p.val.1).afterReserve (reserve p))
          ((childLists p.val.2).afterReserve (reserve p)),
        (∀ p, (plan p).reserve = reserve p ∧ (packing p).pairs = (plan p).packing.pairs ∧
          (packing p).leftRest = (plan p).packing.leftRest ∧ (packing p).rightRest = (plan p).packing.rightRest) ∧
        ∀ p, p.val.1 ∈ part.classes none →
          (∀ x ∈ (childLists p.val.1).coreChildren,
            ∃ l : Leaf, (Sum.inl x, Sum.inr l) ∈ (packing p).pairs) ∧
          (∀ x ∈ (childLists p.val.2).coreChildren,
            ∃ l : Leaf, (Sum.inr l, Sum.inl x) ∈ (packing p).pairs) := by
  classical
  let plans := fun p => exists_ranked_core_child_packing O available part hDisj hEven hDegree hLeaves p
  choose plan hReserve using plans
  let packing (p : part.grouped.pairs) := (plan p).packing.reindex (hReserve p).2.1 (hReserve p).2.2.1
  refine ⟨plan, packing, fun p => ⟨(hReserve p).1, rfl, rfl, rfl⟩, fun p hp => ⟨?_, ?_⟩⟩
  · intro x hx
    obtain ⟨l, _, hl⟩ := ((hReserve p).2.2.2 hp).1 x hx
    exact ⟨l, hl⟩
  · intro x hx
    obtain ⟨l, _, hl⟩ := ((hReserve p).2.2.2 hp).2 x hx
    exact ⟨l, hl⟩

end HarmoniousTrees.Compact
