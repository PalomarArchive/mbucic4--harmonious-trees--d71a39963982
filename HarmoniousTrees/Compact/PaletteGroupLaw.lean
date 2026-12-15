module

public import HarmoniousTrees.FiniteExpectations

@[expose] public section

/-! How uniform selection of a palette group controls the usage of each type. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact

variable {I : Type*}

/-- At most one group contains the specified type, since the groups are disjoint. -/
theorem uniform_group_cost_le {M : ℕ} (hM : 0 < M) (group : Fin M × Fin 4 ↪ I)
    (i : I) (cost : Fin M → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hCost : ∀ j, cost j ≤ A)
    (hZero : ∀ j, (∀ k : Fin 4, group (j, k) ≠ i) → cost j ≤ 0) :
    let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    (FiniteLaw.uniform (Fin M)).expect cost ≤ A / M := by
  classical
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  by_cases hi : ∃ t : Fin M × Fin 4, group t = i
  · obtain ⟨⟨j₀, k₀⟩, hj₀⟩ := hi
    have hPoint (j : Fin M) : cost j ≤ if j = j₀ then A else 0 := by
      by_cases hj : j = j₀
      · simp [hj, hCost]
      · rw [ite_eq_right hj]
        apply hZero
        intro k hk
        exact hj (congrArg Prod.fst (group.injective (hk.trans hj₀.symm)))
    apply ((FiniteLaw.uniform (Fin M)).expect_le hPoint).trans_eq
    unfold FiniteLaw.expect
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, FiniteLaw.uniform,
      Fintype.card_fin, div_eq_mul_inv, mul_comm]
  · have hPoint (j : Fin M) : cost j ≤ 0 := hZero j (fun k hk => hi ⟨(j, k), hk⟩)
    exact ((FiniteLaw.uniform (Fin M)).expect_le hPoint).trans
      (by simpa only [FiniteLaw.expect_const] using (show 0 ≤ A / (M : ℝ) by positivity))

end HarmoniousTrees.Compact
