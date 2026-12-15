module

public import HarmoniousTrees.Compact.ReserveExposure

@[expose] public section

/-! Concentrate the weighted probe visits of translated reserve cycles. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact TradePlacement

variable {G I J : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype I] [Fintype J]

noncomputable def weightedShiftVisits (shape : Finset G) (μ : I → ℝ) (probe : I → Finset G) (z : G) : ℝ :=
  ∑ i, μ i * ((translated shape z ∩ probe i).card : ℝ)

theorem weightedShiftVisits_mean_le (shape : Finset G) (μ : I → ℝ) (probe : I → Finset G)
    (hμ₀ : ∀ i, 0 ≤ μ i) (hμ : ∑ i, μ i = 1) (B : ℕ) (hProbe : ∀ i, (probe i).card ≤ B)
    (law : FiniteLaw G)
    (hDom : ∀ f : G → ℝ, (∀ x, 0 ≤ f x) → law.expect f ≤ 2 * (FiniteLaw.uniform G).expect f) :
    law.expect (weightedShiftVisits shape μ probe) ≤ 2 * (shape.card : ℝ) * B / Fintype.card G := by
  classical
  have hCost (z : G) : 0 ≤ weightedShiftVisits shape μ probe z :=
    sum_nonneg (fun i _ => mul_nonneg (hμ₀ i) (Nat.cast_nonneg _))
  have hMean : (FiniteLaw.uniform G).expect (weightedShiftVisits shape μ probe) ≤
      (shape.card : ℝ) * B / Fintype.card G := by
    unfold FiniteLaw.expect weightedShiftVisits
    simp only [mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ i, μ i * (FiniteLaw.uniform G).expect (fun z => ((translated (shape) z ∩ probe i).card : ℝ)) := by
        apply sum_congr rfl
        intro i _
        rw [FiniteLaw.expect, mul_sum]
        exact sum_congr rfl (fun z _ => by ring)
      _ ≤ ∑ i, μ i * ((shape.card : ℝ) * B / Fintype.card G) := by
        apply sum_le_sum
        intro i _
        rw [translated_visit_mean]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hProbe i) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)) (hμ₀ i)
      _ = _ := by rw [← sum_mul, hμ, one_mul]
  exact ((hDom _ hCost).trans (mul_le_mul_of_nonneg_left hMean (by norm_num))).trans_eq (by ring)

theorem exists_reserve_with_weighted_probes {C : Type*} [Fintype C]
    (initial : J → Finset G) (shape : ℕ → J → Finset G) (k : ℕ)
    (hBudget : ∀ n < k, 2 * (∑ j, (shape n j).card * ((initial j).card + ∑ i ∈ range n, (shape i j).card)) ≤
      Fintype.card G)
    (μ : I → ℝ) (hμ₀ : ∀ i, 0 ≤ μ i) (hμ : ∑ i, μ i = 1)
    (side : C → J) (probe : C → I → Finset G) (B : C → ℕ) (hSize : ∀ c i, (probe c i).card ≤ B c)
    (H : C → ℝ) (hH : ∀ c, 0 < H c)
    (hCap : ∀ c n z, weightedShiftVisits (shape n (side c)) μ (probe c) z ≤ H c)
    {w : ℝ} (hw : 0 < w) (hLog : 1 ≤ Real.log w)
    (b : C → ℝ) (hFail : ∑ c, Real.exp (-b c) < 1) :
    ∃ history : Fin k → G, legalReserveHistory initial shape k history ∧ ∀ c,
      historyScore (fun n _ => weightedShiftVisits (shape n (side c)) μ (probe c)) k history <
        w * (∑ n ∈ range k, 2 * ((shape n (side c)).card : ℝ) * B c / Fintype.card G) +
          b c * H c / Real.log w := by
  classical
  obtain ⟨next, hDom, hLegal⟩ := exists_reserve_history_law initial shape k hBudget
  obtain ⟨history, hPath, hProbe⟩ := exists_history_palette_bounds_varying next
    (fun c n _ => weightedShiftVisits (shape n (side c)) μ (probe c))
    (fun c n => 2 * ((shape n (side c)).card : ℝ) * B c / Fintype.card G) H hH hw hLog
    (fun c n _ z => ⟨sum_nonneg (fun i _ => mul_nonneg (hμ₀ i) (Nat.cast_nonneg _)), hCap c n z⟩)
    (fun c n history => weightedShiftVisits_mean_le (shape n (side c)) μ (probe c) hμ₀ hμ (B c)
      (hSize c) (next n history) (hDom n history))
    (fun _ _ => by positivity) k b hFail
  exact ⟨history, hLegal k le_rfl history hPath, hProbe⟩

noncomputable def weightedSiteProbe (μ : I → ℝ) (probe : I → Finset G) (sites : Finset G) : ℝ :=
  ∑ i, μ i * ((sites ∩ probe i).card : ℝ)

omit [Fintype G] [Fintype J] in
theorem reserveSites_probe_le_history (initial : J → Finset G) (shape : ℕ → J → Finset G)
    (side : J) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (probe : I → Finset G) (k : ℕ) (history : Fin k → G) :
    weightedSiteProbe μ probe (reserveSites initial shape k history side) ≤
      weightedSiteProbe μ probe (initial side) +
        historyScore (fun n _ => weightedShiftVisits (shape n side) μ probe) k history := by
  classical
  induction k with
  | zero => simp [reserveSites, historyScore]
  | succ k ih =>
    let old := reserveSites initial shape k (Fin.init history) side
    let z := history (Fin.last k)
    let placed := translated (shape k side) z
    change weightedSiteProbe μ probe (old ∪ placed) ≤
      weightedSiteProbe μ probe (initial side) +
        (historyScore (fun n _ => weightedShiftVisits (shape n side) μ probe) k (Fin.init history) +
          weightedShiftVisits (shape k side) μ probe z)
    have hStep : weightedSiteProbe μ probe (old ∪ placed) ≤
        weightedSiteProbe μ probe old + weightedShiftVisits (shape k side) μ probe z := by
      simp only [weightedSiteProbe, weightedShiftVisits, ← sum_add_distrib, ← mul_add]
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hμ i)
      rw [show (old ∪ placed) ∩ probe i = (old ∩ probe i) ∪ (placed ∩ probe i) from union_inter_distrib_right ..]
      exact_mod_cast card_union_le (old ∩ probe i) (placed ∩ probe i)
    exact (hStep.trans (add_le_add (ih (Fin.init history)) le_rfl)).trans_eq (add_assoc ..)

end HarmoniousTrees.Compact
