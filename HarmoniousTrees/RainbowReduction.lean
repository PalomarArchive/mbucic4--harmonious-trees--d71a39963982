module

public import HarmoniousTrees.Main
public import HarmoniousTrees.RainbowLimits

@[expose] public section

/-!
The order statistics of leaf quotas and the counterexample-sequence reduction
used in the proof of `thm:rainbow` in the manuscript (lines 5832–5844).
-/

namespace HarmoniousTrees

open Filter
open scoped Topology

noncomputable def largestQuota {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup (leafNeighbourCount G)

abbrev DistinctPair (V : Type*) := {p : V × V // p.1 ≠ p.2}

noncomputable def secondQuota {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact Finset.univ.sup (fun p : DistinctPair V =>
    min (leafNeighbourCount G p.val.1) (leafNeighbourCount G p.val.2))

theorem leafNeighbourCount_le_largestQuota {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) : leafNeighbourCount G v ≤ largestQuota G :=
  Finset.le_sup (Finset.mem_univ v)

theorem exists_topTwoQuotas {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V) :
    ∃ u v : V, u ≠ v ∧ largestQuota G = leafNeighbourCount G u ∧
      secondQuota G = leafNeighbourCount G v ∧ leafNeighbourCount G v ≤ leafNeighbourCount G u := by
  classical
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (leafNeighbourCount G)
  have hNonempty : (Finset.univ.erase u).Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne u
    exact ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩⟩
  obtain ⟨v, hv, hMax⟩ := Finset.exists_mem_eq_sup (Finset.univ.erase u) hNonempty
    (leafNeighbourCount G)
  have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
  have hOrder := leafNeighbourCount_le_largestQuota G v
  change largestQuota G = leafNeighbourCount G u at hu
  rw [hu] at hOrder
  have hAway (w : V) (hw : w ≠ u) : leafNeighbourCount G w ≤ leafNeighbourCount G v := by
    rw [← hMax]
    exact Finset.le_sup (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩)
  refine ⟨u, v, hvu.symm, hu, le_antisymm ?_ ?_, hOrder⟩
  · unfold secondQuota
    apply Finset.sup_le
    intro p _
    by_cases h : p.val.1 = u
    · have hne : p.val.2 ≠ u := by
        intro hy
        exact p.property (h.trans hy.symm)
      exact (min_le_right _ _).trans (hAway _ hne)
    · exact (min_le_left _ _).trans (hAway _ h)
  · unfold secondQuota
    let p : DistinctPair V := ⟨(u, v), hvu.symm⟩
    have hPair := Finset.le_sup (f := fun p : DistinctPair V =>
      min (leafNeighbourCount G p.val.1) (leafNeighbourCount G p.val.2)) (Finset.mem_univ p)
    simpa only [p, min_eq_right hOrder] using hPair

theorem secondQuota_le_largestQuota {V : Type*} [Fintype V] (G : SimpleGraph V) :
    secondQuota G ≤ largestQuota G := by
  classical
  unfold secondQuota
  exact Finset.sup_le fun p _ => (min_le_left _ _).trans (leafNeighbourCount_le_largestQuota G p.val.1)

theorem largestQuota_add_secondQuota_le_card {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) : largestQuota G + secondQuota G ≤ Nat.card V := by
  obtain ⟨u, v, huv, hu, hv, _⟩ := exists_topTwoQuotas G
  have hd : Disjoint (leafNeighbours G u) (leafNeighbours G v) := Set.disjoint_left.mpr (by
    intro w hw hu'
    exact huv (hw.2 v hu'.1).symm)
  rw [hu, hv]
  exact (Set.ncard_union_eq hd).ge.trans (Set.ncard_le_card _)

/-- A finite tree of at least two vertices with no rainbow bijection. -/
structure RainbowCounterexample where
  order : ℕ
  atLeastTwo : 2 ≤ order
  graph : SimpleGraph (Fin order)
  tree : graph.IsTree
  noRainbow : ¬ ∃ label : Fin order → ZMod order, IsRainbowBijection graph label

noncomputable def RainbowCounterexample.q₁ (T : RainbowCounterexample) : ℕ := largestQuota T.graph

noncomputable def RainbowCounterexample.q₂ (T : RainbowCounterexample) : ℕ := secondQuota T.graph

theorem RainbowCounterexample.q₂_le_q₁ (T : RainbowCounterexample) : T.q₂ ≤ T.q₁ :=
  secondQuota_le_largestQuota _

theorem RainbowCounterexample.q₁_add_q₂_le_order (T : RainbowCounterexample) :
    T.q₁ + T.q₂ ≤ T.order := by
  have hn : 1 < T.order := by have := T.atLeastTwo; omega
  let : Nontrivial (Fin T.order) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hn)
  simpa [RainbowCounterexample.q₁, RainbowCounterexample.q₂] using
    largestQuota_add_secondQuota_le_card T.graph

private theorem exists_counterexample (h : ¬ RainbowTheorem) (K N : ℕ) :
    ∃ T : RainbowCounterexample, N ≤ T.order ∧ K ≤ T.order - 1 - T.q₁ := by
  classical
  unfold RainbowTheorem at h
  push Not at h
  obtain ⟨n, hn, G, hTree, hQuota, hNo⟩ := h K (max N 2)
  have hn₂ : 2 ≤ n := by omega
  have hn' : 1 < n := by omega
  let : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hn')
  obtain ⟨u, _, _, hu, _, _⟩ := exists_topTwoQuotas G
  refine ⟨⟨n, hn₂, G, hTree, fun ⟨label, hLabel⟩ => hNo label hLabel⟩,
    le_trans (le_max_left N 2) hn, ?_⟩
  change K ≤ n - 1 - largestQuota G
  have := hQuota u
  omega

/-- Negating the rainbow theorem gives counterexamples of strictly increasing order. -/
theorem counterexample_sequence (h : ¬ RainbowTheorem) :
    ∃ T : ℕ → RainbowCounterexample, StrictMono (fun i => (T i).order) ∧
      ∀ i, i ≤ (T i).order - 1 - (T i).q₁ := by
  classical
  choose pick hOrder hDeficit using exists_counterexample h
  let T : ℕ → RainbowCounterexample := fun i => Nat.rec (pick 0 2)
    (fun k previous => pick (k + 1) (previous.order + 1)) i
  refine ⟨T, strictMono_nat_of_lt_succ (fun i => ?_), ?_⟩
  · exact hOrder (i + 1) ((T i).order + 1)
  · intro i
    cases i with
    | zero => exact hDeficit 0 2
    | succ i => exact hDeficit (i + 1) ((T i).order + 1)

/-- The top-two quota stability conclusion, applied to rainbow counterexamples. -/
def TopTwoStability : Prop :=
  ∀ T : ℕ → RainbowCounterexample, StrictMono (fun i => (T i).order) →
    Tendsto (fun i => ((T i).order - ((T i).q₁ : ℝ) - (T i).q₂) / (T i).order) atTop (𝓝 0)

/-- The one-hub conclusion of the manuscript, stated as absence of counterexamples. -/
def OneHubCompletion : Prop :=
  ∀ T : ℕ → RainbowCounterexample, StrictMono (fun i => (T i).order) →
    Tendsto (fun i => ((T i).order - 1 - ((T i).q₁ : ℝ)) / (T i).order) atTop (𝓝 0) →
    Tendsto (fun i => (T i).order - 1 - ((T i).q₁ : ℝ)) atTop atTop → False

/-- The two-hub conclusion of the manuscript, stated as absence of counterexamples. -/
def TwoHubCompletion : Prop :=
  ∀ T : ℕ → RainbowCounterexample, StrictMono (fun i => (T i).order) →
    Tendsto (fun i => ((T i).order - ((T i).q₁ : ℝ) - (T i).q₂) /
      min ((T i).q₁ : ℝ) (T i).q₂) atTop (𝓝 0) →
    Tendsto (fun i => min ((T i).q₁ : ℝ) (T i).q₂) atTop atTop → False

/-- Subsequence argument deriving the rainbow theorem from stability and the two hub cases. -/
theorem rainbow_of_stability_and_hubs (hTopTwo : TopTwoStability)
    (hOneHub : OneHubCompletion) (hTwoHubs : TwoHubCompletion) : RainbowTheorem := by
  classical
  by_contra hFail
  obtain ⟨T, hStrict, hDeficit⟩ := counterexample_sequence hFail
  have hNatCast : Tendsto (fun i : ℕ => (i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hOrder : Tendsto (fun i : ℕ => ((T i).order : ℝ)) atTop atTop :=
    hNatCast.comp hStrict.tendsto_atTop
  have hStar : Tendsto (fun i => (T i).order - 1 - ((T i).q₁ : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hNatCast
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with i hi
    have hBound := hDeficit i
    have hSum : i + 1 + (T i).q₁ ≤ (T i).order := by omega
    have hSumCast : (i : ℝ) + 1 + (T i).q₁ ≤ (T i).order := by exact_mod_cast hSum
    linarith
  obtain ⟨f, hf, _, hCase⟩ := RainbowLimits.rainbow_subsequence_split
    (fun i => (T i).order) (fun i => (T i).q₁) (fun i => (T i).q₂) hOrder
    (fun _ => Nat.cast_nonneg _) (fun i => by exact_mod_cast (T i).q₂_le_q₁)
    (fun i => by exact_mod_cast (T i).q₁_add_q₂_le_order) (hTopTwo T hStrict) hStar
  rcases hCase with ⟨hSmall, hBig⟩ | ⟨hSmall, hBig⟩
  · exact hOneHub (T ∘ f) (hStrict.comp hf) hSmall hBig
  · exact hTwoHubs (T ∘ f) (hStrict.comp hf) hSmall hBig

/-- The manuscript's final two reductions, composed without new axioms. -/
theorem main_of_stability_hubs_rooted (hTopTwo : TopTwoStability)
    (hOneHub : OneHubCompletion) (hTwoHubs : TwoHubCompletion)
    (hRooted : RootedIntegerTheorem) : MainTheorem :=
  main_of_rainbow_and_rooted (rainbow_of_stability_and_hubs hTopTwo hOneHub hTwoHubs) hRooted

end HarmoniousTrees
