module

public import HarmoniousTrees.Compact.ReservoirImmediate
public import HarmoniousTrees.Compact.ReservoirWalk

@[expose] public section

/-! Charge both the ordinary unmatched core arrows and the terminal
unmatched nonhub leaves to the same weighted surplus. -/

namespace HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout
open scoped BigOperators

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)

theorem unmatched_nonhub_core_split :
    unmatched core seed = (unmatchedNonhubChildren core seed).filterMap MatchedChildren.coreVertex ++ hubChildrenAway O hubs := by
  simp only [unmatched, unmatchedNonhubChildren, List.filterMap_flatMap, List.filterMap_append]

theorem unmatched_nonhub_surplus {M : ℕ} (layout : RequestLayout core seed M)
    (owner : Leaf → V) (hOwner : ∀ u w, w ∈ available u → owner w = u)
    (hSort : Antitone (rankedCoreWeights O available rank)) (values : Batch core layout → ℤ)
    (hg : g ∈ hubs) (hQ : 0 < Q) (hB : 0 < B) (hM : 0 < M) (hMQ : M ≤ Q)
    (hValues : ∀ b, values b ∈ Set.Icc (8 * (Q : ℤ)) (9 * (Q : ℤ))) {K : ℕ} (hScale : Q = K * I) :
    let label := integerLabel core layout values
    let rest := unmatchedNonhubChildren core seed
    let coreShifts := (rest.filterMap MatchedChildren.coreVertex).map (label ∘ O.parent)
    let leafShifts := (rest.filterMap MatchedChildren.leafVertex).map (label ∘ owner)
    let C := max (ordinaryMagnitudeBound hubs.card 0) (13 * K * B)
    (∀ d ∈ coreShifts ++ leafShifts, 0 < d) ∧
      ((coreShifts ++ leafShifts).sum : ℝ) ≤ ((3 + core.partition.exceptions.card : ℕ) : ℝ) * (C : ℝ) *
        ∑ r ∈ Finset.Ico 1 (I + 1), (rankedCoreWeights O available rank r : ℝ) := by
  intro label rest coreShifts leafShifts C
  have hRankWeight (u : {v : V // v ∉ hubs}) :
      rankedCoreWeights O available rank (rank u).val = (children O u.val).card + (available u.val).card := by
    have hr := (rank u).property
    rw [rankedCoreWeights_at_rank O available rank (Finset.mem_Icc.mp hr).1]
    simp only [rankedCoreChildLists, dite_eq_left hr, CoreChildLists.weight, Finset.length_toList]
    have he : (⟨(rank u).val, hr⟩ : Rank I) = rank u := Subtype.ext rfl
    rw [he, Equiv.symm_apply_apply]
  have hSorted (u v : {v : V // v ∉ hubs}) (hRank : (rank u).val ≤ (rank v).val) :
      (children O v.val).card + (available v.val).card ≤ (children O u.val).card + (available u.val).card := by
    rw [← hRankWeight v, ← hRankWeight u]
    exact hSort hRank
  have h := unmatched_core_children_bound core layout available hSorted seed.plan values hB hM hMQ
    (fun i _ => actualRequestShift_le core seed hg hQ i) hValues hScale
  let all := core.partition.grouped.unmatchedChildrenShifts (rankedCoreWeights O available rank) seed.plan
    (rankMagnitude core layout values)
  have hInventory : all.Perm (coreShifts ++ leafShifts) := by
    unfold all
    rw [← unmatched_nonhub_numeric_inventory core seed layout owner hOwner hSort values]
    have he (z : {v : V // v ≠ g} ⊕ Leaf) : label (Sum.elim O.parent owner z) =
        Sum.elim (label ∘ O.parent) (label ∘ owner) z := by cases z <;> rfl
    simpa only [all, label, rest, coreShifts, leafShifts, Function.comp_def, he] using
      separate_child_shifts rest (label ∘ O.parent) (label ∘ owner)
  exact ⟨fun d hd => h.1 d (hInventory.mem_iff.mpr hd), by rw [← hInventory.sum_eq]; exact h.2⟩

theorem unmatched_nodup (hg : g ∈ hubs) : (unmatched core seed).Nodup := by
  have h := CoreReturnRequest.gather_inventory (matched core seed) (unmatched core seed)
  exact (List.nodup_append.mp (h.nodup_iff.mp (request_inventory core seed hg).1)).2.1

theorem unmatched_mem_routed (v : {w : V // w ≠ g}) (hv : v ∈ unmatched core seed) :
    v ∈ (requests core seed).flatMap CoreReturnRequest.coreChildren := by
  refine List.mem_flatMap.mpr ⟨⟨v, none⟩, ?_, List.mem_cons_self ..⟩
  exact List.mem_append_right _ (List.mem_map_of_mem hv)

theorem unmatched_correction_count (hg : g ∈ hubs) (hB : 100 ≤ B) :
    ((unmatched core seed).countP (fun v => decide (v.val ∈ core.exceptionalVertices))) ≤ 3 * B := by
  classical
  let xs := (unmatched core seed).filter (fun v => decide (v.val ∈ core.exceptionalVertices))
  have hNo : xs.Nodup := (unmatched_nodup core seed hg).filter _
  have hSub : xs.toFinset.card ≤ core.exceptionalVertices.card := by
    apply Finset.card_le_card_of_injOn Subtype.val
    · intro v hv
      exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hv)).2
    · exact Subtype.val_injective.injOn
  rw [List.toFinset_card_of_nodup hNo] at hSub
  have hCount : (unmatched core seed).countP (fun v => decide (v.val ∈ core.exceptionalVertices)) ≤ core.exceptionalVertices.card := by
    rw [List.countP_eq_length_filter]
    exact hSub
  exact hCount.trans (exceptionalParents_card Finset.univ core.providers O.totalParent (by omega : 0 < B) core.providerCount.le)

private theorem sum_le_length_mul (l : List ℤ) (cap : ℤ) (h : ∀ x ∈ l, x ≤ cap) : l.sum ≤ cap * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    omega

theorem reservoir_sum_budget {M : ℕ} (layout : RequestLayout core seed M)
    (owner : Leaf → V) (hOwner : ∀ u w, w ∈ available u → owner w = u)
    (hSort : Antitone (rankedCoreWeights O available rank)) (values : Batch core layout → ℤ)
    (hg : g ∈ hubs) (hQ : 0 < Q) (hB : 100 ≤ B) (hM : 0 < M) (hMQ : M ≤ Q)
    (hValues : ∀ b, values b ∈ Set.Icc (8 * (Q : ℤ)) (9 * (Q : ℤ))) {K : ℕ} (hScale : Q = K * I)
    (hubCap : ℕ) (hHubCap : ∀ u ∈ hubs, hubLabel u ≤ hubCap) :
    let label := integerLabel core layout values
    let rest := unmatchedNonhubChildren core seed
    let leafShifts := (rest.filterMap MatchedChildren.leafVertex).map (label ∘ owner)
    let C := max (ordinaryMagnitudeBound hubs.card 0) (13 * K * B)
    (∀ a ∈ leafShifts, 0 < a) ∧
      (((unmatchedShifts core seed).sum + leafShifts.sum : ℤ) : ℝ) ≤
        (((3 + core.partition.exceptions.card : ℕ) : ℝ) * (C : ℝ) *
          ∑ r ∈ Finset.Ico 1 (I + 1), (rankedCoreWeights O available rank r : ℝ)) +
          (hubCap : ℝ) * Fintype.card V + (Q : ℝ) * (3 * (B : ℝ)) := by
  intro label rest leafShifts C
  let coreShifts := (rest.filterMap MatchedChildren.coreVertex).map (label ∘ O.parent)
  let base := (unmatched core seed).map (core.fixed.label ∘ O.parent)
  let hubsPart := (hubChildrenAway O hubs).map (label ∘ O.parent)
  have hSurplus := unmatched_nonhub_surplus core seed layout owner hOwner hSort values hg hQ (by omega) hM hMQ hValues hScale
  have hBase : base = coreShifts ++ hubsPart := by
    have hEq : base = (unmatched core seed).map (label ∘ O.parent) := by
      apply List.map_congr_left
      intro v hv
      have hn := (parent_fixed core seed hg (unmatched_mem_routed core seed v hv)).1
      simp [label, Function.comp_def, integerLabel, hn]
    rw [hEq, unmatched_nonhub_core_split core seed, List.map_append]
  have hHubSum : hubsPart.sum ≤ (hubCap : ℤ) * Fintype.card V := by
    have h := sum_le_length_mul hubsPart (hubCap : ℤ) (fun a ha => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
      have hMem : O.parent v ∈ hubs := (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).2.1
      have hn : O.parent v ∉ core.providers := fun hp => Finset.disjoint_left.mp core.hubsDisjoint hMem hp
      simpa [Function.comp_def, label, integerLabel, hn, core.hubValues _ hMem] using hHubCap _ hMem)
    have hLen : hubsPart.length ≤ Fintype.card V := by
      have hp := nonhub_hub_children_inventory O hubs hg
      have hLen := hp.length_eq
      simp only [List.length_append] at hLen
      have hAway := O.otherChildren_length_add_one
      simp only [hubsPart, List.length_map]
      omega
    exact h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hLen) (Int.natCast_nonneg _))
  let x := (unmatched core seed).map (fun v => (core.fixed.label (O.parent v), decide (v.val ∈ core.exceptionalVertices)))
  have hCount : x.countP Prod.snd ≤ 3 * B := by
    simpa only [x, List.countP_map, Function.comp_def] using unmatched_correction_count core seed hg hB
  have hBaseBudget : (x.map Prod.fst).sum ≤ base.sum := by simp [x, base, List.map_map, Function.comp_def]
  have hAdjusted : (unmatchedShifts core seed).sum ≤ base.sum + (Q : ℤ) * (3 * (B : ℤ)) := by
    simpa [unmatchedShifts, x, List.map_map, Function.comp_def, ProviderLayout.childDisplacement] using
      adjustedShift_sum_le (Q := (Q : ℤ)) (Int.natCast_nonneg Q) x hBaseBudget hCount
  rw [hBase, List.sum_append] at hAdjusted
  have hx : (((unmatchedShifts core seed).sum + leafShifts.sum : ℤ) : ℝ) ≤
      ((coreShifts.sum + leafShifts.sum : ℤ) : ℝ) + (hubCap : ℝ) * Fintype.card V + (Q : ℝ) * (3 * (B : ℝ)) := by
    have hi : (unmatchedShifts core seed).sum + leafShifts.sum ≤
      coreShifts.sum + leafShifts.sum + (hubCap : ℤ) * Fintype.card V + (Q : ℤ) * (3 * (B : ℤ)) := by omega
    exact_mod_cast hi
  refine ⟨fun a ha => hSurplus.1 a (List.mem_append_right _ ha), hx.trans ?_⟩
  have hLeft : ((coreShifts.sum + leafShifts.sum : ℤ) : ℝ) ≤
      (((3 + core.partition.exceptions.card : ℕ) : ℝ) * (C : ℝ) *
        ∑ r ∈ Finset.Ico 1 (I + 1), (rankedCoreWeights O available rank r : ℝ)) := by
    simpa only [List.sum_append] using hSurplus.2
  linarith

theorem unmatched_length_le_core (hg : g ∈ hubs) : (unmatched core seed).length ≤ Fintype.card V := by
  have hParts := (CoreReturnRequest.gather_inventory (matched core seed) (unmatched core seed)).length_eq
  have hAll := (request_inventory core seed hg).2.1.length_eq
  rw [show CoreReturnRequest.gather (matched core seed) (unmatched core seed) = requests core seed from rfl] at hParts
  have hAway := O.otherChildren_length_add_one
  simp only [List.length_append] at hParts hAll
  omega

theorem reservoir_terminal_lower_budget {M : ℕ} (layout : RequestLayout core seed M)
    (owner : Leaf → V) (hOwner : ∀ u w, w ∈ available u → owner w = u)
    (hSort : Antitone (rankedCoreWeights O available rank)) (values : Batch core layout → ℤ)
    (hg : g ∈ hubs) (hQ : 0 < Q) (hB : 100 ≤ B) (hM : 0 < M) (hMQ : M ≤ Q)
    (hValues : ∀ b, values b ∈ Set.Icc (8 * (Q : ℤ)) (9 * (Q : ℤ))) {K : ℕ} (hScale : Q = K * I)
    (hubCap : ℕ) (hHubCap : ∀ u ∈ hubs, hubLabel u ≤ hubCap) {guard : ℤ} (hGuard : 0 ≤ guard)
    (positive : List ℤ)
    (hPositiveSum : positive.sum ≤ (((unmatchedNonhubChildren core seed).filterMap MatchedChildren.leafVertex).map
      (integerLabel core layout values ∘ owner)).sum) :
    let C := max (ordinaryMagnitudeBound hubs.card 0) (13 * K * B)
    (-((70 : ℝ) * Q + (((3 + core.partition.exceptions.card : ℕ) : ℝ) * (C : ℝ) *
      ∑ r ∈ Finset.Ico 1 (I + 1), (rankedCoreWeights O available rank r : ℝ)) +
      (hubCap : ℝ) * Fintype.card V + (Q : ℝ) * (3 * (B : ℝ)) + 2 * (guard : ℝ) * Fintype.card V)) ≤
        ((reservoirWalkLeast Q guard (unmatchedShifts core seed) - positive.sum : ℤ) : ℝ) := by
  intro C
  have hSum := (reservoir_sum_budget core seed layout owner hOwner hSort values hg hQ hB hM hMQ hValues hScale hubCap hHubCap).2
  have hLen : (unmatchedShifts core seed).length ≤ Fintype.card V := by
    simpa only [unmatchedShifts, List.length_map] using unmatched_length_le_core core seed hg
  have hCount : (((unmatchedShifts core seed).countP (fun d => decide (d < 0))) : ℝ) ≤ Fintype.card V :=
    by exact_mod_cast List.countP_le_length.trans hLen
  have hGuardMass := mul_le_mul_of_nonneg_left hCount (show 0 ≤ 2 * (guard : ℝ) by positivity)
  have hPos : (positive.sum : ℝ) ≤ ((((unmatchedNonhubChildren core seed).filterMap MatchedChildren.leafVertex).map
    (integerLabel core layout values ∘ owner)).sum : ℤ) := by exact_mod_cast hPositiveSum
  rw [reservoirWalkLeast_formula]
  dsimp only [C]
  push_cast at hSum hPos ⊢
  linarith

end HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed
