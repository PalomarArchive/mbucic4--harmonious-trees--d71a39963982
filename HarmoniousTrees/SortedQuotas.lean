module

public import HarmoniousTrees.RainbowReduction
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.List.Sort

@[expose] public section

open Filter Finset
open scoped BigOperators Topology

namespace HarmoniousTrees.SortedQuotas

variable {n : ℕ}

/-- The parent vertices in nonincreasing order of the numbers of their leaf neighbours. -/
noncomputable def quotaOrder (G : SimpleGraph (Fin n)) : List (Fin n) :=
  (univ : Finset (Fin n)).toList.mergeSort
    (fun u v => decide (leafNeighbourCount G v ≤ leafNeighbourCount G u))

theorem quotaOrder_length (G : SimpleGraph (Fin n)) : (quotaOrder G).length = n := by
  simp [quotaOrder]

private theorem quotaOrder_nodup (G : SimpleGraph (Fin n)) : (quotaOrder G).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.2 (nodup_toList _)

private theorem quotaOrder_sorted (G : SimpleGraph (Fin n)) :
    (quotaOrder G).Pairwise (fun u v => leafNeighbourCount G v ≤ leafNeighbourCount G u) := by
  let cmp (u v : Fin n) := decide (leafNeighbourCount G v ≤ leafNeighbourCount G u)
  have hTrans (u v w : Fin n) (huv : cmp u v) (hvw : cmp v w) : cmp u w :=
    decide_eq_true ((of_decide_eq_true hvw).trans (of_decide_eq_true huv))
  have hTotal (u v : Fin n) : cmp u v || cmp v u := by
    change (decide (leafNeighbourCount G v ≤ leafNeighbourCount G u) ||
      decide (leafNeighbourCount G u ≤ leafNeighbourCount G v)) = true
    simp [le_total]
  have h := List.pairwise_mergeSort hTrans hTotal (univ : Finset (Fin n)).toList
  exact h.imp (fun hlt => of_decide_eq_true hlt)

noncomputable def orderedVertex (G : SimpleGraph (Fin n)) (i : Fin n) : Fin n :=
  (quotaOrder G)[i.val]'(by rw [quotaOrder_length]; exact i.isLt)

theorem orderedVertex_bijective (G : SimpleGraph (Fin n)) : Function.Bijective (orderedVertex G) := by
  apply Function.Injective.bijective_of_finite
  intro i j hij
  exact Fin.ext ((quotaOrder_nodup G).getElem_inj_iff.1 hij)

/-- Raw quota, extended by zero beyond the list of vertices. -/
noncomputable def raw (G : SimpleGraph (Fin n)) (i : ℕ) : ℕ :=
  if h : i < n then leafNeighbourCount G (orderedVertex G ⟨i, h⟩) else 0

theorem raw_eq_vertex (G : SimpleGraph (Fin n)) (i : Fin n) :
    raw G i = leafNeighbourCount G (orderedVertex G i) := dite_eq_left i.isLt

theorem raw_eq_zero (G : SimpleGraph (Fin n)) {i : ℕ} (hi : n ≤ i) : raw G i = 0 :=
  dite_eq_right (not_lt.2 hi)

theorem raw_antitone (G : SimpleGraph (Fin n)) : Antitone (raw G) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hij
  · exact le_rfl
  by_cases hj : j < n
  · have hi := hij.trans hj
    rw [raw, dite_eq_left hj, raw, dite_eq_left hi]
    exact List.pairwise_iff_getElem.1 (quotaOrder_sorted G)
      i j (by rwa [quotaOrder_length]) (by rwa [quotaOrder_length]) hij
  · rw [raw_eq_zero G (not_lt.1 hj)]
    exact Nat.zero_le _

/-- The normalized quota array used in the manuscript's limit arguments. -/
noncomputable def normalized (G : SimpleGraph (Fin n)) (i : ℕ) : ℝ :=
  (raw G i : ℝ) / (n : ℝ)

theorem normalized_nonnegative (G : SimpleGraph (Fin n)) (i : ℕ) : 0 ≤ normalized G i := by
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem normalized_antitone (G : SimpleGraph (Fin n)) : Antitone (normalized G) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (by exact_mod_cast raw_antitone G hij) (Nat.cast_nonneg _)

theorem sum_leafNeighbourCount_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (∑ v, leafNeighbourCount G v) ≤ Fintype.card V := by
  classical
  let leaves (v : V) : Finset V := univ.filter (fun w => IsLeafAt G w v)
  have hCard (v : V) : (leaves v).card = leafNeighbourCount G v := by
    have hSet : (leaves v : Set V) = leafNeighbours G v := by
      ext w
      simp [leaves, leafNeighbours]
    rw [← Set.ncard_coe_finset, hSet]
  have hDisjoint : ((univ : Finset V) : Set V).PairwiseDisjoint leaves := by
    intro u _ v _ huv
    apply disjoint_left.mpr
    intro w hwu hwv
    have hu : IsLeafAt G w u := (mem_filter.1 hwu).2
    have hv : IsLeafAt G w v := (mem_filter.1 hwv).2
    exact huv (hu.2 v hv.1).symm
  simpa only [hCard, card_biUnion hDisjoint, card_univ] using
    (card_le_card (subset_univ ((univ : Finset V).biUnion leaves)))

theorem raw_sum_le_order (G : SimpleGraph (Fin n)) (s : Finset ℕ) :
    (∑ i ∈ s, raw G i) ≤ n := by
  have hPadded : (∑ i ∈ s.filter (· < n), raw G i) = ∑ i ∈ s, raw G i := by
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    split_ifs with hi
    · rfl
    · exact (raw_eq_zero G (not_lt.1 hi)).symm
  have hSubset : s.filter (· < n) ⊆ range n := fun i hi =>
    mem_range.2 (mem_filter.1 hi).2
  have hFull : (∑ i ∈ range n, raw G i) = ∑ v, leafNeighbourCount G v := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [raw_eq_vertex]
    exact Fintype.sum_bijective (orderedVertex G) (orderedVertex_bijective G) _ _ (fun _ => rfl)
  rw [← hPadded]
  calc
    _ ≤ ∑ i ∈ range n, raw G i := sum_le_sum_of_subset_of_nonneg hSubset (by simp)
    _ ≤ n := by rw [hFull]; simpa using sum_leafNeighbourCount_le_card G

theorem normalized_mass_le_one (G : SimpleGraph (Fin n)) (s : Finset ℕ) :
    (∑ i ∈ s, normalized G i) ≤ 1 := by
  by_cases hn : n = 0
  · subst n
    simp [normalized]
  · have hnR : 0 < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    simp only [normalized, ← sum_div, div_le_one hnR, ← Nat.cast_sum]
    exact_mod_cast raw_sum_le_order G s

theorem top_raw (T : RainbowCounterexample) : raw T.graph 0 = T.q₁ := by
  have h0 : 0 < T.order := by have := T.atLeastTwo; omega
  have hLower : raw T.graph 0 ≤ T.q₁ := by
    rw [raw, dite_eq_left h0]
    exact leafNeighbourCount_le_largestQuota T.graph _
  apply le_antisymm hLower
  change largestQuota T.graph ≤ _
  unfold largestQuota
  apply Finset.sup_le
  intro v _
  obtain ⟨i, rfl⟩ := (orderedVertex_bijective T.graph).2 v
  rw [← raw_eq_vertex]
  exact raw_antitone T.graph (Nat.zero_le i.val)

theorem second_raw (T : RainbowCounterexample) : raw T.graph 1 = T.q₂ := by
  classical
  have h1 : 1 < T.order := by have := T.atLeastTwo; omega
  have h0 : 0 < T.order := by omega
  let i₀ : Fin T.order := ⟨0, h0⟩
  let i₁ : Fin T.order := ⟨1, h1⟩
  let v₀ := orderedVertex T.graph i₀
  let v₁ := orderedVertex T.graph i₁
  have hDistinct : v₀ ≠ v₁ := fun h =>
    (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val ((orderedVertex_bijective T.graph).1 h))
  have hFirst : raw T.graph 0 = leafNeighbourCount T.graph v₀ := raw_eq_vertex T.graph i₀
  have hSecond : raw T.graph 1 = leafNeighbourCount T.graph v₁ := raw_eq_vertex T.graph i₁
  have hDescending : leafNeighbourCount T.graph v₁ ≤ leafNeighbourCount T.graph v₀ := by
    rw [← hFirst, ← hSecond]
    exact raw_antitone T.graph (by omega)
  have hLower : raw T.graph 1 ≤ T.q₂ := by
    rw [hSecond]
    change leafNeighbourCount T.graph v₁ ≤ secondQuota T.graph
    unfold secondQuota
    let _ : DecidableEq (Fin T.order) := fun u v => Classical.propDecidable (u = v)
    let p : {p : Fin T.order × Fin T.order // p.1 ≠ p.2} := ⟨(v₀, v₁), hDistinct⟩
    have hp := Finset.le_sup
      (f := fun p : {p : Fin T.order × Fin T.order // p.1 ≠ p.2} =>
        min (leafNeighbourCount T.graph p.val.1) (leafNeighbourCount T.graph p.val.2))
      (mem_univ p)
    simpa only [p, min_eq_right hDescending] using hp
  have hOther (w : Fin T.order) (hw : w ≠ v₀) :
      leafNeighbourCount T.graph w ≤ raw T.graph 1 := by
    obtain ⟨i, rfl⟩ := (orderedVertex_bijective T.graph).2 w
    have hi : 1 ≤ i.val := by
      by_contra! hi
      have he : i = i₀ := Fin.ext (by change i.val = 0; omega)
      exact hw (congrArg (orderedVertex T.graph) he)
    rw [← raw_eq_vertex]
    exact raw_antitone T.graph hi
  apply le_antisymm hLower
  change secondQuota T.graph ≤ _
  unfold secondQuota
  apply Finset.sup_le
  intro p _
  by_cases hp : p.val.1 = v₀
  · have hne : p.val.2 ≠ v₀ := fun h => p.property (hp.trans h.symm)
    exact (min_le_right _ _).trans (hOther _ hne)
  · exact (min_le_left _ _).trans (hOther _ hp)

theorem top_normalized (T : RainbowCounterexample) :
    normalized T.graph 0 = (T.q₁ : ℝ) / (T.order : ℝ) := by
  rw [normalized, top_raw T]

theorem second_normalized (T : RainbowCounterexample) :
    normalized T.graph 1 = (T.q₂ : ℝ) / (T.order : ℝ) := by
  rw [normalized, second_raw T]

theorem sum_top_two_normalized (T : RainbowCounterexample) :
    normalized T.graph 0 + normalized T.graph 1 =
      (↑(T.q₁ + T.q₂) : ℝ) / (T.order : ℝ) := by
  rw [top_normalized T, second_normalized T, ← add_div, Nat.cast_add]

/-- The activity threshold after dividing the leaf counts by the graph order. -/
noncomputable def normalizedThreshold (n : ℕ) : ℝ := (n : ℝ) ^ (-(1 / 1000 : ℝ))

noncomputable def active (G : SimpleGraph (Fin n)) : Finset ℕ := by
  classical
  exact (range n).filter (fun j => (n : ℝ) ^ (999 / 1000 : ℝ) ≤ (raw G j : ℝ))

theorem mem_active_iff_raw (G : SimpleGraph (Fin n)) (hn : 0 < n) (j : ℕ) :
    j ∈ active G ↔ (n : ℝ) ^ (999 / 1000 : ℝ) ≤ (raw G j : ℝ) := by
  classical
  rw [active, mem_filter, mem_range]
  refine and_iff_right_of_imp ?_
  intro h
  by_contra! hj
  rw [raw_eq_zero G hj, Nat.cast_zero] at h
  exact (not_le.2 (Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _)) h

theorem mem_active_iff_normalized (G : SimpleGraph (Fin n)) (hn : 0 < n) (j : ℕ) :
    j ∈ active G ↔ normalizedThreshold n ≤ normalized G j := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.2 hn
  have hExponent : (999 / 1000 : ℝ) - 1 = -(1 / 1000 : ℝ) := by norm_num
  have hDivide : (n : ℝ) ^ (999 / 1000 : ℝ) / (n : ℝ) = normalizedThreshold n := by
    rw [← Real.rpow_sub_one hnR.ne', hExponent, normalizedThreshold]
  rw [mem_active_iff_raw G hn, normalized, ← hDivide]
  exact (div_le_div_iff_of_pos_right hnR).symm

theorem active_downward_closed (G : SimpleGraph (Fin n)) (hn : 0 < n)
    {i j : ℕ} (hij : i ≤ j) (hj : j ∈ active G) : i ∈ active G := by
  rw [mem_active_iff_normalized G hn] at hj ⊢
  exact hj.trans (normalized_antitone G hij)

theorem active_card_le (G : SimpleGraph (Fin n)) (hn : 0 < n) :
    ((active G).card : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by
  have hMul : ((active G).card : ℝ) * normalizedThreshold n ≤ 1 := calc
    _ = ∑ _j ∈ active G, normalizedThreshold n := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ active G, normalized G j := by
      exact sum_le_sum (fun j hj => (mem_active_iff_normalized G hn j).1 hj)
    _ ≤ 1 := normalized_mass_le_one G _
  have hPos : 0 < (n : ℝ) ^ (1 / 1000 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _
  rw [normalizedThreshold, Real.rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv] at hMul
  simpa only [one_mul] using (div_le_iff₀ hPos).1 hMul

theorem normalizedThreshold_tendsto {order : ℕ → ℕ} (ho : Tendsto order atTop atTop) :
    Tendsto (fun i => normalizedThreshold (order i)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (show 0 < (1 / 1000 : ℝ) by norm_num)).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp ho)

theorem eventually_heavy_active (T : ℕ → RainbowCounterexample)
    (ho : StrictMono (fun i => (T i).order)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ j, ε ≤ normalized (T i).graph j → j ∈ active (T i).graph := by
  filter_upwards [(normalizedThreshold_tendsto ho.tendsto_atTop).eventually (Iio_mem_nhds hε)]
    with i hi j hj
  have hPos : 0 < (T i).order := by have := (T i).atLeastTwo; omega
  exact (mem_active_iff_normalized (T i).graph hPos j).2 ((Set.mem_Iio.1 hi).le.trans hj)

theorem topTwoStability_of_normalized_sum
    (hMass : ∀ T : ℕ → RainbowCounterexample, StrictMono (fun i => (T i).order) →
      Tendsto (fun i => normalized (T i).graph 0 + normalized (T i).graph 1) atTop (𝓝 1)) :
    TopTwoStability := by
  intro T hOrder
  have hFormula :
      (fun i => ((T i).order - ((T i).q₁ : ℝ) - (T i).q₂) / (T i).order) =
        fun i => 1 - (normalized (T i).graph 0 + normalized (T i).graph 1) := by
    funext i
    rw [sum_top_two_normalized, Nat.cast_add]
    have hn : 0 < ((T i).order : ℝ) :=
      Nat.cast_pos.2 (by have := (T i).atLeastTwo; omega)
    field_simp [hn.ne']
    ring
  rw [hFormula]
  simpa only [sub_self] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub (hMass T hOrder)

end HarmoniousTrees.SortedQuotas
