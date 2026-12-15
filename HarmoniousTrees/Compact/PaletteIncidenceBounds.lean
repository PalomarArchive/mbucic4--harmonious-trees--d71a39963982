module

public import HarmoniousTrees.Compact.PaletteIncidenceSchedule
public import HarmoniousTrees.Compact.PaletteBatchIncidence

@[expose] public section

/-! Mean and pointwise bounds for one block of a weighted incidence score. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact

variable {I E : Type*} [DecidableEq I] [DecidableEq E]
variable {n : ℕ} [NeZero n]

theorem paletteIncidenceScore_nonnegative (types : Finset I) (observations : Finset E)
    (weight : I → ℝ) (hWeight : ∀ i, 0 ≤ weight i) (test : I → E → Prop) :
    0 ≤ paletteIncidenceScore types observations weight test := by
  classical
  unfold paletteIncidenceScore
  exact sum_nonneg (fun i _ => sum_nonneg (fun e _ => by split_ifs <;> first | exact hWeight i | rfl))

theorem paletteIncidenceScore_expect_le (types : Finset I) (observations : Finset E)
    (weight : I → ℝ) (hWeight : ∀ i, 0 ≤ weight i)
    (test : I → E → ZMod n × ZMod n × ZMod n → Prop) (d : ZMod n) (S : Finset (ZMod n))
    (hProbe : ∀ i ∈ types, ∀ e ∈ observations, ∃ probe : PalettePairProbe n,
      ∀ p, test i e p → probe.value d p ∈ S)
    (law : FiniteLaw (ZMod n × ZMod n × ZMod n)) (K : ℝ) (hK : 0 ≤ K)
    (hDom : ∀ f : ZMod n × ZMod n × ZMod n → ℝ, (∀ p, 0 ≤ f p) → law.expect f ≤
      K * (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).expect f) :
    law.expect (fun p => paletteIncidenceScore types observations weight (fun i e => test i e p)) ≤
      (K * (2 * S.card / n)) * observations.card * ∑ i ∈ types, weight i := by
  classical
  let probeTest (q : types × observations) p := test q.1.val q.2.val p
  have hFun : (fun p => paletteIncidenceScore types observations weight (fun i e => test i e p)) =
      weightedIncidences (fun q : types × observations => weight q.1.val) probeTest := by
    funext p
    simp only [paletteIncidenceScore, weightedIncidences, Fintype.sum_prod_type, probeTest]
    rw [← attach_eq_univ, ← types.sum_attach
      (fun i => ∑ e ∈ observations, if test i e p then weight i else 0)]
    apply sum_congr rfl
    intro i _
    rw [← attach_eq_univ]
    exact (observations.sum_attach (fun e => if test i.val e p then weight i.val else 0)).symm
  rw [hFun]
  refine (expect_weightedIncidences_le law _ probeTest (fun _ => K * (2 * S.card / n))
    (fun x => hWeight x.1.val) (fun x => ?_)).trans_eq ?_
  · obtain ⟨probe, h⟩ := hProbe x.1.val x.1.property x.2.val x.2.property
    exact (law.probability_mono h).trans (probe.probability_hit_factor_le d S law K hK hDom)
  · simp only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    rw [← mul_sum, ← sum_mul, ← attach_eq_univ, types.sum_attach weight]
    ring

theorem paletteIncidenceScore_row_le (types : Finset I) (observations : Finset E)
    (weight : I → ℝ) (test : I → E → Prop) {B : ℕ} {M : ℝ}
    (hM : 0 ≤ M) (hWeight : ∀ i ∈ types, weight i ≤ M)
    (hRows : ∀ i ∈ types, let _ := Classical.propDecidable
      (observations.filter (test i)).card ≤ B) :
    paletteIncidenceScore types observations weight test ≤ types.card * B * M := by
  classical
  unfold paletteIncidenceScore
  calc
    _ = ∑ i ∈ types, ∑ e ∈ observations.filter (test i), weight i := by simp only [sum_filter]
    _ ≤ ∑ _ ∈ types, (B : ℝ) * M := by
      apply sum_le_sum
      intro i hi
      refine (sum_le_sum (fun _ _ => hWeight i hi)).trans ?_
      simp only [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hRows i hi) hM
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

theorem paletteIncidenceScore_column_le (types : Finset I) (observations : Finset E)
    (weight : I → ℝ) (test : I → E → Prop) {B : ℕ} {M : ℝ}
    (hM : 0 ≤ M) (hWeight : ∀ i ∈ types, weight i ≤ M)
    (hColumns : ∀ e ∈ observations, let _ := Classical.propDecidable
      (types.filter (fun i => test i e)).card ≤ B) :
    paletteIncidenceScore types observations weight test ≤ observations.card * B * M := by
  classical
  unfold paletteIncidenceScore
  rw [sum_comm]
  calc
    _ = ∑ e ∈ observations, ∑ i ∈ types.filter (fun i => test i e), weight i := by simp only [sum_filter]
    _ ≤ ∑ _ ∈ observations, (B : ℝ) * M := by
      apply sum_le_sum
      intro e he
      refine (sum_le_sum (fun i hi => hWeight i (mem_filter.mp hi).1)).trans ?_
      simp only [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hColumns e he) hM
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

/-- The total estimated mean only counts each type and observation pair once. -/
theorem sum_incidence_batch_masses (known newTypes : ℕ → Finset I) (seen newObs : ℕ → Finset E)
    (hZeroTypes : known 0 = ∅) (hZeroObs : seen 0 = ∅)
    (hTypes : ∀ j, known (j + 1) = known j ∪ newTypes j)
    (hObs : ∀ j, seen (j + 1) = seen j ∪ newObs j)
    (hTypeDisj : ∀ j, Disjoint (known j) (newTypes j)) (hObsDisj : ∀ j, Disjoint (seen j) (newObs j))
    (weight : I → ℝ) (k : ℕ) :
    (∑ j ∈ range k,
      (((newObs j).card : ℝ) * (∑ i ∈ known j, weight i) +
        ((seen j).card : ℝ) * (∑ i ∈ newTypes j, weight i) +
        ((newObs j).card : ℝ) * (∑ i ∈ newTypes j, weight i))) =
      ((seen k).card : ℝ) * ∑ i ∈ known k, weight i := by
  induction k with
  | zero => simp [hZeroTypes, hZeroObs]
  | succ k ih =>
    rw [sum_range_succ, ih, hTypes k, hObs k, sum_union (hTypeDisj k),
      card_union_of_disjoint (hObsDisj k)]
    push_cast
    ring

theorem filter_card_le_probe_intersection {G : Type*} [DecidableEq G]
    (sites : Finset I) (label : I → G) (hLabel : Set.InjOn label sites)
    (probe : Finset G) (test : I → Prop) [DecidablePred test]
    (hTest : ∀ i ∈ sites, test i → label i ∈ probe) :
    (sites.filter test).card ≤ (sites.image label ∩ probe).card := by
  have hInj : Set.InjOn label (sites.filter test) := hLabel.mono (by
    intro i hi
    exact (mem_filter.mp hi).1)
  rw [← card_image_of_injOn hInj]
  apply card_le_card
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  obtain ⟨hSite, hHit⟩ := mem_filter.mp hi
  exact mem_inter.mpr ⟨mem_image_of_mem _ hSite, hTest i hSite hHit⟩

end HarmoniousTrees.Compact
