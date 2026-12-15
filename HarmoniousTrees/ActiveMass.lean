module

public import HarmoniousTrees.SortedQuotas

@[expose] public section

open Finset Filter
open scoped BigOperators Topology

namespace HarmoniousTrees.ActiveMass

open SortedQuotas

set_option maxRecDepth 8192

variable {n : ℕ}

noncomputable def leafSet (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter fun w => IsLeafAt G w v

theorem mem_leafSet (G : SimpleGraph (Fin n)) {v w : Fin n} :
    w ∈ leafSet G v ↔ IsLeafAt G w v := by
  classical
  simp [leafSet]

theorem card_leafSet (G : SimpleGraph (Fin n)) (v : Fin n) :
    (leafSet G v).card = leafNeighbourCount G v := by
  have h : (leafSet G v : Set (Fin n)) = leafNeighbours G v := by
    ext w
    exact mem_leafSet G
  rw [← Set.ncard_coe_finset, h]

/-- Vertices of degree one, with each listed once. -/
noncomputable def leafVertices (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  univ.biUnion (leafSet G)

theorem mem_leafVertices (G : SimpleGraph (Fin n)) (v : Fin n) :
    v ∈ leafVertices G ↔ ∃ u, IsLeafAt G v u := by
  simp [leafVertices, mem_leafSet]

/-- The complement of the leaves. In a connected graph on at least two
vertices, these are exactly the vertices of degree at least two. -/
noncomputable def nonleaves (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  univ \ leafVertices G

theorem mem_nonleaves_iff_degree_ge_two (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (hn : 2 ≤ n) (v : Fin n) :
    v ∈ nonleaves G ↔ 2 ≤ G.degree v := by
  have hNontrivial : Nontrivial (Fin n) :=
    Fintype.one_lt_card_iff_nontrivial.1 (by simpa using (show 1 < n by omega))
  have hPositive : 0 < G.degree v :=
    (G.degree_pos_iff_exists_adj v).2 (hG.preconnected.exists_adj_of_nontrivial v)
  have hLeaf : (∃ u, IsLeafAt G v u) ↔ G.degree v = 1 := by
    rw [G.degree_eq_one_iff_existsUnique_adj]
    rfl
  simp only [nonleaves, Finset.mem_sdiff, mem_univ, true_and, mem_leafVertices, hLeaf]
  omega

theorem raw_sum_add_nonleaves (G : SimpleGraph (Fin n)) :
    (∑ i ∈ range n, raw G i) + (nonleaves G).card = n := by
  have hDisjoint : ((univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (leafSet G) := by
    intro u _ v _ huv
    apply disjoint_left.2
    intro w hwu hwv
    exact huv (((mem_leafSet G).1 hwu).2 v ((mem_leafSet G).1 hwv).1).symm
  have hSum : (∑ i ∈ range n, raw G i) = (leafVertices G).card := by
    rw [leafVertices, card_biUnion hDisjoint, ← Fin.sum_univ_eq_sum_range]
    simp only [raw_eq_vertex, card_leafSet]
    exact Fintype.sum_bijective (orderedVertex G) (orderedVertex_bijective G) _ _ (fun _ => rfl)
  rw [hSum, nonleaves, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have hle : (leafVertices G).card ≤ n := by
    simpa using card_le_card (subset_univ (leafVertices G))
  omega

/-- A pair of adjacent leaves forms its own component. -/
private theorem walk_of_adjacent_leaves (G : SimpleGraph (Fin n)) {u v : Fin n}
    (hu : IsLeafAt G u v) (hv : IsLeafAt G v u) {start finish : Fin n}
    (p : G.Walk start finish) (hStart : start = u ∨ start = v) :
    finish = u ∨ finish = v := by
  induction p with
  | nil => exact hStart
  | cons hAdj p ih =>
    apply ih
    rcases hStart with rfl | rfl
    · exact Or.inr (hu.2 _ hAdj)
    · exact Or.inl (hv.2 _ hAdj)

noncomputable def parents (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  univ.filter fun v => 0 < leafNeighbourCount G v

theorem parents_subset_nonleaves (G : SimpleGraph (Fin n)) (hG : G.Connected) (hn : 3 ≤ n) :
    parents G ⊆ nonleaves G := by
  intro v hv
  have hPos := (mem_filter.1 hv).2
  have hNonempty : (leafSet G v).Nonempty :=
    card_pos.1 (by rwa [card_leafSet])
  obtain ⟨u, hu⟩ := hNonempty
  have hLeafU := (mem_leafSet G).1 hu
  refine mem_sdiff.2 ⟨mem_univ v, ?_⟩
  intro hLeafV
  obtain ⟨w, hw⟩ := (mem_leafVertices G v).1 hLeafV
  have hwu : u = w := hw.2 _ hLeafU.1.symm
  subst w
  have hSubset : (univ : Finset (Fin n)) ⊆ {u, v} := by
    intro t _
    obtain ⟨p⟩ := hG.preconnected u t
    simpa only [mem_insert, mem_singleton] using
      walk_of_adjacent_leaves G hLeafU hw p (Or.inl rfl)
  have hCard : n ≤ ({u, v} : Finset (Fin n)).card := by
    simpa using card_le_card hSubset
  have hTwo : ({u, v} : Finset (Fin n)).card ≤ 2 :=
    (card_pair hLeafU.1.ne).le
  omega

theorem count_parents_le_nonleaves (G : SimpleGraph (Fin n)) (hG : G.Connected) (hn : 3 ≤ n) :
    (parents G).card ≤ (nonleaves G).card :=
  card_le_card (parents_subset_nonleaves G hG hn)

noncomputable def positiveRanks (G : SimpleGraph (Fin n)) : Finset ℕ :=
  (range n).filter (fun j => 0 < raw G j)

theorem card_positiveRanks_le (G : SimpleGraph (Fin n)) (hG : G.Connected) (hn : 3 ≤ n) :
    (positiveRanks G).card ≤ (nonleaves G).card := by
  let vertex (j : ℕ) : Fin n :=
    if h : j < n then orderedVertex G ⟨j, h⟩ else ⟨0, by omega⟩
  have hIndex {j : ℕ} (hj : j ∈ positiveRanks G) : j < n :=
    mem_range.1 (mem_filter.1 hj).1
  have hInj : Set.InjOn vertex (positiveRanks G : Set ℕ) := by
    intro i hi j hj h
    have hOrdered := (orderedVertex_bijective G).1
      (show orderedVertex G ⟨i, hIndex hi⟩ = orderedVertex G ⟨j, hIndex hj⟩ by
        simpa only [vertex, dite_eq_left (hIndex hi), dite_eq_left (hIndex hj)] using h)
    exact congrArg Fin.val hOrdered
  have hSubset : (positiveRanks G).image vertex ⊆ parents G := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hv
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have h := (mem_filter.1 hj).2
    simpa only [raw, vertex, dite_eq_left (hIndex hj)] using h
  rw [← card_image_of_injOn hInj]
  exact (card_le_card hSubset).trans (count_parents_le_nonleaves G hG hn)

noncomputable def smallThreshold (n : ℕ) : ℝ := (Real.log n) ^ (200000 : ℕ)

/-- The intermediate parents have quota at least the logarithmic cutoff
and fall below the active cutoff. The indices are in the sorted array. -/
noncomputable def intermediate (G : SimpleGraph (Fin n)) : Finset ℕ :=
  (range n \ active G).filter (fun j => smallThreshold n ≤ (raw G j : ℝ))

theorem mem_intermediate (G : SimpleGraph (Fin n)) (hn : 0 < n) (j : ℕ) :
    j ∈ intermediate G ↔ j < n ∧
      (Real.log n) ^ 200000 ≤ (raw G j : ℝ) ∧ (raw G j : ℝ) < (n : ℝ) ^ (999 / 1000 : ℝ) := by
  rw [intermediate, mem_filter, Finset.mem_sdiff, mem_range, mem_active_iff_raw G hn, not_le,
    smallThreshold]
  tauto

noncomputable def intermediateLeaves (G : SimpleGraph (Fin n)) : ℕ :=
  ∑ j ∈ intermediate G, raw G j

private noncomputable def smallRanks (G : SimpleGraph (Fin n)) : Finset ℕ :=
  ((range n \ active G).filter (fun j => ¬ smallThreshold n ≤ (raw G j : ℝ))).filter
    (fun j => 0 < raw G j)

private theorem small_sum_le (G : SimpleGraph (Fin n)) (hG : G.Connected) (hn : 3 ≤ n)
    (hLog : 0 ≤ Real.log n) :
    (∑ j ∈ smallRanks G, (raw G j : ℝ)) ≤ ((nonleaves G).card : ℝ) * smallThreshold n := by
  have hSubset : smallRanks G ⊆ positiveRanks G := by
    intro j hj
    exact mem_filter.2 ⟨(Finset.mem_sdiff.1 (mem_filter.1 (mem_filter.1 hj).1).1).1,
      (mem_filter.1 hj).2⟩
  calc
    _ ≤ ∑ _j ∈ smallRanks G, smallThreshold n := by
      apply sum_le_sum
      intro j hj
      have h : ¬ smallThreshold n ≤ (raw G j : ℝ) :=
        (mem_filter.1 (mem_filter.1 hj).1).2
      exact (le_total (raw G j : ℝ) (smallThreshold n)).resolve_right h
    _ = ((smallRanks G).card : ℝ) * smallThreshold n := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (card_le_card hSubset).trans (card_positiveRanks_le G hG hn))
      (pow_nonneg hLog _)

private theorem quota_partition (G : SimpleGraph (Fin n)) :
    (∑ j ∈ active G, raw G j) + intermediateLeaves G +
        (∑ j ∈ smallRanks G, raw G j) + (nonleaves G).card = n := by
  have hActive : active G ⊆ range n := by unfold active; exact filter_subset _ _
  have hPart := sum_sdiff (f := raw G) hActive
  have hSplit := sum_filter_add_sum_filter_not (range n \ active G)
    (fun j => smallThreshold n ≤ (raw G j : ℝ)) (raw G)
  have hDropZero :
      (∑ j ∈ smallRanks G, raw G j) =
        ∑ j ∈ (range n \ active G).filter (fun j => ¬ smallThreshold n ≤ (raw G j : ℝ)),
          raw G j := by
    rw [smallRanks, sum_filter]
    exact sum_congr rfl (fun j _ => by split_ifs with hj <;> omega)
  have hInter : intermediateLeaves G =
      ∑ j ∈ (range n \ active G).filter (fun j => smallThreshold n ≤ (raw G j : ℝ)),
        raw G j := rfl
  have hTotal := raw_sum_add_nonleaves G
  omega

/-- The concentration bound used once the dense and diffuse cases are
excluded. The hypotheses are their concrete numerical consequences. -/
theorem active_normalized_sum_ge (G : SimpleGraph (Fin n)) (hG : G.Connected) (hn : 3 ≤ n)
    (hLog : 2 ≤ Real.log n)
    (hNonleaves : ((nonleaves G).card : ℝ) ≤ (n : ℝ) / (Real.log n) ^ 500000)
    (hIntermediate : (intermediateLeaves G : ℝ) < (n : ℝ) / (2 * (Real.log n) ^ 500)) :
    1 - 1 / (Real.log n) ^ 500 ≤ ∑ j ∈ active G, normalized G j := by
  let l := Real.log n
  have hl : 2 ≤ l := hLog
  have hlPos : 0 < l := by linarith
  have hnPos : 0 < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hParts : (∑ j ∈ active G, (raw G j : ℝ)) + (intermediateLeaves G : ℝ) +
      (∑ j ∈ smallRanks G, (raw G j : ℝ)) + ((nonleaves G).card : ℝ) = (n : ℝ) := by
    exact_mod_cast quota_partition G
  have hSmall : (∑ j ∈ smallRanks G, (raw G j : ℝ)) ≤ (n : ℝ) / l ^ 300000 := calc
    _ ≤ ((nonleaves G).card : ℝ) * l ^ 200000 := small_sum_le G hG hn hlPos.le
    _ ≤ ((n : ℝ) / l ^ 500000) * l ^ 200000 :=
      mul_le_mul_of_nonneg_right hNonleaves (pow_nonneg hlPos.le _)
    _ = _ := by
      have hPow : l ^ 500000 = l ^ 300000 * l ^ 200000 := by rw [← pow_add]
      rw [hPow, div_mul_eq_div_div, div_mul_cancel₀ _ (pow_ne_zero _ hlPos.ne')]
  have hSmallBudget (k : ℕ) (hk : 502 ≤ k) :
      (n : ℝ) / l ^ k ≤ (n : ℝ) / (4 * l ^ 500) := by
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity)
    calc
      4 * l ^ 500 ≤ l ^ 2 * l ^ 500 :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hl]) (pow_nonneg hlPos.le _)
      _ = l ^ 502 := by rw [← pow_add]
      _ ≤ l ^ k := pow_le_pow_right₀ (by linarith) hk
  have hBigBudget :
      (n : ℝ) / (4 * l ^ 500) + (n : ℝ) / (4 * l ^ 500) + (n : ℝ) / (2 * l ^ 500) =
        (n : ℝ) / l ^ 500 := by
    simp only [div_mul_eq_div_div_swap]
    ring
  have hActive : (n : ℝ) - (n : ℝ) / l ^ 500 ≤ ∑ j ∈ active G, (raw G j : ℝ) := by
    have h1 := hNonleaves.trans (hSmallBudget 500000 (by decide))
    have h2 := hSmall.trans (hSmallBudget 300000 (by decide))
    have h3 : (intermediateLeaves G : ℝ) < (n : ℝ) / (2 * l ^ 500) := hIntermediate
    linarith only [h1, h2, h3, hBigBudget, hParts]
  simp only [normalized, ← sum_div]
  apply (le_div_iff₀ hnPos).2
  change (1 - 1 / l ^ 500) * (n : ℝ) ≤ _
  calc
    _ = (n : ℝ) - (n : ℝ) / l ^ 500 := by ring
    _ ≤ _ := hActive

theorem eventually_active_mass (T : ℕ → RainbowCounterexample)
    (hOrder : StrictMono (fun i => (T i).order))
    (hNonleaves : ∀ᶠ i in atTop, ((nonleaves (T i).graph).card : ℝ) ≤
      ((T i).order : ℝ) / (Real.log (T i).order) ^ 500000)
    (hIntermediate : ∀ᶠ i in atTop, (intermediateLeaves (T i).graph : ℝ) <
      ((T i).order : ℝ) / (2 * (Real.log (T i).order) ^ 500)) :
    ∀ᶠ i in atTop, 1 - 1 / (Real.log (T i).order) ^ 500 ≤
      ∑ j ∈ active (T i).graph, normalized (T i).graph j := by
  have hRealOrder : Tendsto (fun i => ((T i).order : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hOrder.tendsto_atTop
  have hLogLimit : Tendsto (fun i => Real.log (T i).order) atTop atTop :=
    Real.tendsto_log_atTop.comp hRealOrder
  filter_upwards [hLogLimit.eventually_ge_atTop 2, hOrder.tendsto_atTop.eventually_ge_atTop 3,
    hNonleaves, hIntermediate] with i hLog hn hI hM
  exact active_normalized_sum_ge (T i).graph (T i).tree.connected hn hLog hI hM

end HarmoniousTrees.ActiveMass
