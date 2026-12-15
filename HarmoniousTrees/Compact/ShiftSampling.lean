module

public import HarmoniousTrees.TradePlacement
public import HarmoniousTrees.FiniteExpectations

@[expose] public section

/-! Sampling legal translations of the reserved trades. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact TradePlacement

variable {G J : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G] [Fintype J]

theorem exists_legal_shift_law (shape blocked : J → Finset G)
    (hHalf : 2 * (∑ j, (shape j).card * (blocked j).card) ≤ Fintype.card G) :
    ∃ law : FiniteLaw G,
      (∀ z, 0 < law.weight z → ∀ j, Disjoint (translated (shape j) z) (blocked j)) ∧
      ∀ f : G → ℝ, (∀ z, 0 ≤ f z) → law.expect f ≤ 2 * (FiniteLaw.uniform G).expect f := by
  obtain ⟨weight, hTotal, hBound, hDisjoint⟩ := exists_good_shift_law shape blocked hHalf
  let law : FiniteLaw G := ⟨weight, fun z => (hBound z).1, hTotal⟩
  refine ⟨law, hDisjoint, ?_⟩
  intro f hF
  unfold FiniteLaw.expect
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  have hCoin : 2 * (FiniteLaw.uniform G).weight z = 2 / (Fintype.card G : ℝ) := by
    simp [FiniteLaw.uniform, div_eq_mul_inv]
  rw [← mul_assoc, hCoin]
  exact mul_le_mul_of_nonneg_right (hBound z).2 (hF z)

omit [Fintype J] in
theorem translated_visit_mean (shape probe : Finset G) :
    (FiniteLaw.uniform G).expect (fun z => ((translated shape z ∩ probe).card : ℝ)) =
      (shape.card : ℝ) * probe.card / Fintype.card G := by
  classical
  have hCount (z : G) : ((translated shape z ∩ probe).card : ℝ) =
      ∑ y ∈ shape, if y + z ∈ probe then 1 else 0 := by
    have hEq : translated shape z ∩ probe = (shape.filter (fun y => y + z ∈ probe)).image (fun y => y + z) := by
      ext x
      simp only [mem_inter, translated, mem_image, mem_filter]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hx⟩
        exact ⟨y, ⟨hy, hx⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hx⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, hx⟩
    rw [hEq, card_image_of_injective _ (add_left_injective z), ← sum_filter]
    simp
  have hVisits (y : G) : (∑ z : G, if y + z ∈ probe then (1 : ℝ) else 0) = probe.card := by
    calc
      _ = ∑ z : G, if z ∈ probe then (1 : ℝ) else 0 := Fintype.sum_equiv (Equiv.addLeft y) _ _ (fun _ => rfl)
      _ = _ := by rw [← sum_filter, filter_mem_eq_inter, univ_inter]; simp
  unfold FiniteLaw.expect
  simp only [hCount, FiniteLaw.uniform, mul_sum]
  rw [sum_comm]
  simp only [← mul_sum, hVisits, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  ring

/-- The overlap count is controlled by the size of the trade times the size
of the probe, even though all of the trade's sites translate together. -/
theorem legal_shift_expected_visit_le (shape blocked : J → Finset G)
    (hHalf : 2 * (∑ j, (shape j).card * (blocked j).card) ≤ Fintype.card G) :
    ∃ law : FiniteLaw G,
      (∀ z, 0 < law.weight z → ∀ j, Disjoint (translated (shape j) z) (blocked j)) ∧
      ∀ j probe, law.expect (fun z => ((translated (shape j) z ∩ probe).card : ℝ)) ≤
        2 * ((shape j).card : ℝ) * probe.card / Fintype.card G := by
  obtain ⟨law, hLaw, hDom⟩ := exists_legal_shift_law shape blocked hHalf
  refine ⟨law, hLaw, ?_⟩
  intro j probe
  apply (hDom _ (fun _ => by positivity)).trans_eq
  rw [translated_visit_mean]
  ring

end HarmoniousTrees.Compact
