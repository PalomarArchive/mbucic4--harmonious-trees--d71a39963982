module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Select enough independent providers, and bound the number of vertices
with exceptionally many provider children. -/

namespace HarmoniousTrees.Compact

open scoped BigOperators

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
private theorem low_rank_count (candidates : Finset V) (rank : V → ℕ) (m : ℕ)
    (hInj : Set.InjOn rank (candidates : Set V)) (hPos : ∀ v ∈ candidates, 0 < rank v) :
    (candidates.filter (fun v => rank v ≤ m)).card ≤ m := by
  let low := candidates.filter (fun v => rank v ≤ m)
  have hMap (v : V) (hv : v ∈ low) : rank v ∈ Finset.Icc 1 m := by
    obtain ⟨hv, hm⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_Icc.mpr ⟨hPos v hv, hm⟩
  have hCard := Finset.card_le_card_of_injOn rank hMap
    (fun _ hu _ hv he => hInj (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 he)
  simpa [Nat.card_Icc] using hCard

omit [DecidableEq V] in
private theorem high_degree_count (candidates : Finset V) (degree : V → ℕ) {I k B : ℕ}
    (hB : 0 < B) (hSum : ∑ v ∈ candidates, degree v ≤ 2 * (I + k)) :
    (candidates.filter (fun v => B < degree v)).card ≤ 2 * (I / B) + 2 + 2 * k := by
  let high := candidates.filter (fun v => B < degree v)
  have hCount : B * high.card ≤ 2 * (I + k) := calc
    _ = ∑ _v ∈ high, B := by simp [Nat.mul_comm]
    _ ≤ ∑ v ∈ high, degree v := Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2.le)
    _ ≤ ∑ v ∈ candidates, degree v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := hSum
  have hI : I ≤ B * (I / B + 1) := by
    have hDiv := Nat.div_add_mod I B
    have hRem := Nat.mod_lt I hB
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hK : k ≤ B * k := by simpa using Nat.mul_le_mul_right k (show 1 ≤ B by omega)
  apply Nat.le_of_mul_le_mul_left _ hB
  calc
    _ ≤ 2 * (I + k) := hCount
    _ ≤ 2 * (B * (I / B + 1) + B * k) := Nat.mul_le_mul_left _ (Nat.add_le_add hI hK)
    _ = _ := by ring

/-- The marked vertices lie in one bipartition class, above the rank cut,
and have degree at most `B`. One is available for `Q` and the other `48m`
vertices supply opposite pairs. -/
theorem exists_marked_in_one_class (candidates : Finset V) (rank degree : V → ℕ) (colour : V → Bool)
    {I k B : ℕ} (hB : 0 < B) (hLarge : 4 + 2 * k ≤ I / B)
    (hCandidates : 100 * (I / B) ≤ candidates.card)
    (hRankInj : Set.InjOn rank (candidates : Set V)) (hRankPos : ∀ v ∈ candidates, 0 < rank v)
    (hDegree : ∑ v ∈ candidates, degree v ≤ 2 * (I + k)) :
    ∃ (chosen : Finset V) (c : Bool), chosen.card = 48 * (I / B) + 1 ∧
      ∀ v ∈ chosen, v ∈ candidates ∧ I / B < rank v ∧ degree v ≤ B ∧ colour v = c := by
  let low := candidates.filter (fun v => rank v ≤ I / B)
  let high := candidates.filter (fun v => B < degree v)
  let after := candidates \ (low ∪ high)
  have hLow : low.card ≤ I / B := low_rank_count candidates rank _ hRankInj hRankPos
  have hHigh : high.card ≤ 2 * (I / B) + 2 + 2 * k := high_degree_count candidates degree hB hDegree
  have hUnion := Finset.card_union_le low high
  have hRemaining : candidates.card ≤ after.card + (low ∪ high).card := Finset.card_le_card_sdiff_add_card
  have hEnough : 2 * (48 * (I / B) + 1) ≤ after.card := by omega
  let yes := after.filter (fun v => colour v = true)
  let no := after.filter (fun v => colour v = false)
  have hByColour : yes.card + no.card = after.card := by
    have h := Finset.card_filter_add_card_filter_not (s := after) (fun v => colour v = true)
    have he : (after.filter (fun v => ¬colour v = true)) = no := by
      ext v
      cases colour v <;> simp [no, *]
    rwa [he] at h
  have hLargeClass : ∃ c : Bool, 48 * (I / B) + 1 ≤ (after.filter fun v => colour v = c).card := by
    by_cases h : 48 * (I / B) + 1 ≤ yes.card
    · exact ⟨true, h⟩
    · exact ⟨false, show 48 * (I / B) + 1 ≤ no.card by omega⟩
  obtain ⟨c, hClass⟩ := hLargeClass
  obtain ⟨chosen, hChosen, hCard⟩ := Finset.exists_subset_card_eq hClass
  refine ⟨chosen, c, hCard, fun v hv => ?_⟩
  obtain ⟨hAfter, hc⟩ := Finset.mem_filter.mp (hChosen hv)
  obtain ⟨hBefore, hBlocked⟩ := Finset.mem_sdiff.mp hAfter
  refine ⟨hBefore, ?_, ?_, hc⟩
  · by_contra! bad
    exact hBlocked (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hBefore, bad⟩))
  · by_contra! bad
    exact hBlocked (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hBefore, bad⟩))

/-- The graph-level marking. The forest degree sum and its bipartition
supply the inputs to the counting argument. -/
theorem exists_marked_providers [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) (candidates : Finset V) (rank : V → ℕ) {I k B : ℕ}
    (hCard : Fintype.card V ≤ I + k) (hB : 0 < B) (hLarge : 4 + 2 * k ≤ I / B)
    (hCandidates : 100 * (I / B) ≤ candidates.card)
    (hRankInj : Set.InjOn rank (candidates : Set V)) (hRankPos : ∀ v ∈ candidates, 0 < rank v) :
    ∃ (q : V) (providers : Finset V), q ∉ providers ∧ providers.card = 48 * (I / B) ∧
      (∀ v ∈ insert q providers, v ∈ candidates ∧ I / B < rank v ∧ G.degree v ≤ B) ∧
      ∀ u ∈ insert q providers, ∀ v ∈ insert q providers, ¬G.Adj u v := by
  have hNE : candidates.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, _⟩ := hNE
  let _ : Nonempty V := ⟨x⟩
  have hEdges : G.edgeFinset.card ≤ Fintype.card V := by
    have hForest := hG.ncard_edgeSet_add_one_le_card
    have hCount : G.edgeFinset.card = G.edgeSet.ncard := by rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    rw [hCount, ← Nat.card_eq_fintype_card]
    omega
  have hDegree : ∑ v ∈ candidates, G.degree v ≤ 2 * (I + k) := calc
    _ ≤ ∑ v, G.degree v := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
    _ ≤ _ := Nat.mul_le_mul_left _ (hEdges.trans hCard)
  let two := hG.coloringTwo
  let colour (v : V) : Bool := decide (two v = 1)
  have hColourInj : Function.Injective (fun i : Fin 2 => decide (i = 1)) := by decide
  obtain ⟨chosen, c, hChosen, hSpec⟩ := exists_marked_in_one_class candidates rank (fun v => G.degree v) colour
    hB hLarge hCandidates hRankInj hRankPos hDegree
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < chosen.card)
  let providers := chosen.erase q
  have hProviders : providers.card = 48 * (I / B) := by
    rw [Finset.card_erase_of_mem hq, hChosen]
    omega
  have hSet : insert q providers = chosen := Finset.insert_erase hq
  refine ⟨q, providers, Finset.notMem_erase q chosen, hProviders, ?_, ?_⟩
  · intro v hv
    have h := hSpec v (hSet ▸ hv)
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · intro u hu v hv hadj
    have hU := (hSpec u (hSet ▸ hu)).2.2.2
    have hV := (hSpec v (hSet ▸ hv)).2.2.2
    exact two.valid hadj (hColourInj (hU.trans hV.symm))

variable {P : Type*} [DecidableEq P]

def providerChildren (providers : Finset P) (parent : P → V) (v : V) : Finset P :=
  providers.filter (fun p => parent p = v)

def exceptionalParents (vertices : Finset V) (providers : Finset P) (parent : P → V)
    (B m : ℕ) : Finset V :=
  vertices.filter fun v => 16 * m / B < (providerChildren providers parent v).card

omit [DecidableEq P] in
/-- More than `16m/B` provider children at each exceptional vertex and a
total of at most `48m` provider children give at most `3B` exceptions. -/
theorem exceptionalParents_card (vertices : Finset V) (providers : Finset P) (parent : P → V)
    {B m : ℕ} (hB : 0 < B) (hProviders : providers.card ≤ 48 * m) :
    (exceptionalParents vertices providers parent B m).card ≤ 3 * B := by
  let exc := exceptionalParents vertices providers parent B m
  let cutoff := 16 * m / B + 1
  have hTotal : cutoff * exc.card ≤ 48 * m := calc
    _ = ∑ _v ∈ exc, cutoff := by simp [Nat.mul_comm]
    _ ≤ ∑ v ∈ exc, (providerChildren providers parent v).card :=
      Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
    _ = (providers.filter (fun p => parent p ∈ exc)).card := by
      exact Finset.sum_card_fiberwise_eq_card_filter providers exc parent
    _ ≤ providers.card := Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ _ := hProviders
  have hStep : 16 * m < cutoff * B := by
    have hDiv := Nat.div_add_mod (16 * m) B
    have hRem := Nat.mod_lt (16 * m) hB
    have hComm : (16 * m / B) * B = B * (16 * m / B) := Nat.mul_comm _ _
    unfold cutoff
    rw [Nat.add_mul, Nat.one_mul, hComm]
    omega
  by_contra! bad
  have hHigh : 48 * m < cutoff * (3 * B) := by
    have h := Nat.mul_lt_mul_of_pos_left hStep (show 0 < 3 by decide)
    convert h using 1 <;> ring
  exact (Nat.not_lt_of_ge hTotal) (hHigh.trans_le (Nat.mul_le_mul_left _ bad.le))

omit [DecidableEq P] in
theorem exceptionalParents_disjoint_marked {G : SimpleGraph V} (vertices marked : Finset V)
    (providers : Finset P) (vertex parent : P → V) (B m : ℕ)
    (hMarked : ∀ p ∈ providers, vertex p ∈ marked)
    (hParent : ∀ p ∈ providers, G.Adj (vertex p) (parent p))
    (hIndependent : ∀ u ∈ marked, ∀ v ∈ marked, ¬G.Adj u v) :
    Disjoint (exceptionalParents vertices providers parent B m) marked := by
  apply Finset.disjoint_left.mpr
  intro v hv hMark
  have hMany := (Finset.mem_filter.mp hv).2
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt hMany)
  obtain ⟨hp', he⟩ := Finset.mem_filter.mp hp
  exact hIndependent (vertex p) (hMarked p hp') v hMark (he ▸ hParent p hp')

end HarmoniousTrees.Compact
