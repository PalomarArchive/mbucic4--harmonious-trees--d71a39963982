module

public import HarmoniousTrees.Compact.QuartetTesting

@[expose] public section

/-! Labelling a batch of four independent marked vertices and all their new edges. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact

variable {G E : Type*} [AddCommGroup G] [Fintype G] [Fintype E]

/-- Each new edge has one previously labelled endpoint with label `oldEnd`.
The proposed group is accepted while preserving injectivity of labels and colours. -/
theorem exists_quartet_batch_law (L B : Finset G) (slot : E → Fin 4) (oldEnd : E → G) (d : G)
    (hSame : ∀ e f, slot e = slot f → oldEnd e = oldEnd f → e = f)
    (hSize : 2 * (4 * L.card + Fintype.card E * B.card + 16 + (Fintype.card E) ^ 2) ≤ Fintype.card G) :
    ∃ law : FiniteLaw (G × G × G),
      (∀ p, 0 < law.weight p →
        Function.Injective (quartet d p) ∧ (∀ i, quartet d p i ∉ L) ∧
        Function.Injective (fun e => quartet d p (slot e) + oldEnd e) ∧
        ∀ e, quartet d p (slot e) + oldEnd e ∉ B) ∧
      ∀ f : G × G × G → ℝ, (∀ p, 0 ≤ f p) →
        law.expect f ≤ 2 * (FiniteLaw.uniform (G × G × G)).expect f := by
  classical
  let Pair := {ij : Fin 4 × Fin 4 // ij.1 ≠ ij.2}
  let Cross := {ef : E × E // slot ef.1 ≠ slot ef.2}
  let tests : (Fin 4 × L) ⊕ (E × B) ⊕ Pair ⊕ Cross → QuartetTest G :=
    fun t => match t with
    | .inl ⟨i, y⟩ => .fixed i y
    | .inr (.inl ⟨e, y⟩) => .fixed (slot e) (y.val - oldEnd e)
    | .inr (.inr (.inl ij)) => .difference ij.val.1 ij.val.2 ij.property 0
    | .inr (.inr (.inr ef)) => .difference (slot ef.val.1) (slot ef.val.2) ef.property
        (oldEnd ef.val.1 - oldEnd ef.val.2)
  have hPairs : Fintype.card Pair ≤ 16 := by
    calc
      _ ≤ Fintype.card (Fin 4 × Fin 4) := Fintype.card_le_of_injective
        (Subtype.val : Pair → Fin 4 × Fin 4) Subtype.val_injective
      _ = 16 := by simp
  have hCross : Fintype.card Cross ≤ (Fintype.card E) ^ 2 := by
    simpa only [Fintype.card_prod, pow_two] using Fintype.card_le_of_injective
      (Subtype.val : Cross → E × E) Subtype.val_injective
  have hCount : 2 * Fintype.card ((Fin 4 × L) ⊕ (E × B) ⊕ Pair ⊕ Cross) ≤ Fintype.card G := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    omega
  obtain ⟨law, hSupports, hLoad⟩ := exists_tested_quartet_law tests d hCount
  refine ⟨law, ?_, hLoad⟩
  intro p hp
  have hAccept := hSupports p hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j he
    by_contra hne
    apply hAccept (.inr (.inr (.inl ⟨(i, j), hne⟩)))
    change quartet d p j - quartet d p i = 0
    exact sub_eq_zero.mpr he.symm
  · intro i hi
    exact hAccept (.inl (i, ⟨_, hi⟩)) rfl
  · intro e f he
    by_cases h : slot e = slot f
    · exact hSame e f h (add_left_cancel (by simpa only [h] using he))
    · exfalso
      apply hAccept (.inr (.inr (.inr ⟨(e, f), h⟩)))
      change quartet d p (slot f) - quartet d p (slot e) = oldEnd e - oldEnd f
      exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm] using he.symm)
  · intro e he
    apply hAccept (.inr (.inl (e, ⟨_, he⟩)))
    change quartet d p (slot e) = quartet d p (slot e) + oldEnd e - oldEnd e
    rw [add_sub_cancel_right]

variable {J : Type*} [Fintype J]

noncomputable def quartetOccupancy (d : G) (slot : J → Fin 4) (offset : J → G)
    (sites : Finset G) (p : G × G × G) : ℝ := by
  classical
  exact ∑ j, if quartet d p (slot j) + offset j ∈ sites then 1 else 0

omit [Fintype G] in
theorem quartetOccupancy_range (d : G) (slot : J → Fin 4) (offset : J → G)
    (sites : Finset G) (p : G × G × G) :
    0 ≤ quartetOccupancy d slot offset sites p ∧ quartetOccupancy d slot offset sites p ≤ Fintype.card J := by
  classical
  unfold quartetOccupancy
  constructor
  · exact sum_nonneg (fun j _ => by split_ifs <;> norm_num)
  · calc
      _ ≤ ∑ _j : J, (1 : ℝ) := sum_le_sum (fun j _ => by split_ifs <;> norm_num)
      _ = _ := by simp

/-- Counting the batch's visits to a test set needs only its single-coordinate
marginals. Both proposed labels and proposed edge colours have this form. -/
theorem quartetOccupancy_uniform_mean (d : G) (slot : J → Fin 4) (offset : J → G)
    (sites : Finset G) :
    (FiniteLaw.uniform (G × G × G)).expect (quartetOccupancy d slot offset sites) =
      (Fintype.card J : ℝ) * ((sites.card : ℝ) / Fintype.card G) := by
  classical
  let uni := FiniteLaw.uniform (G × G × G)
  change uni.expect _ = _
  unfold FiniteLaw.expect quartetOccupancy
  simp only [mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  calc
    _ = ∑ j, uni.probability (fun p => quartet d p (slot j) + offset j ∈ sites) := by
      apply sum_congr rfl
      intro j _
      unfold FiniteLaw.probability
      apply sum_congr rfl
      intro p _
      by_cases h : quartet d p (slot j) + offset j ∈ sites <;> simp [h]
    _ = _ := by simp only [uni, quartet_probability_offset_mem, sum_const, card_univ, nsmul_eq_mul]

theorem quartetOccupancy_mean_factor_le (d : G) (slot : J → Fin 4) (offset : J → G)
    (sites : Finset G) (law : FiniteLaw (G × G × G)) (K : ℝ)
    (hDom : ∀ f : G × G × G → ℝ, (∀ p, 0 ≤ f p) →
      law.expect f ≤ K * (FiniteLaw.uniform (G × G × G)).expect f) :
    law.expect (quartetOccupancy d slot offset sites) ≤
      K * (Fintype.card J : ℝ) * sites.card / Fintype.card G := by
  apply (hDom _ (fun p => (quartetOccupancy_range d slot offset sites p).1)).trans_eq
  rw [quartetOccupancy_uniform_mean]
  ring

theorem quartetOccupancy_mean_le (d : G) (slot : J → Fin 4) (offset : J → G)
    (sites : Finset G) (law : FiniteLaw (G × G × G))
    (hDom : ∀ f : G × G × G → ℝ, (∀ p, 0 ≤ f p) →
      law.expect f ≤ 2 * (FiniteLaw.uniform (G × G × G)).expect f) :
    law.expect (quartetOccupancy d slot offset sites) ≤
      2 * (Fintype.card J : ℝ) * sites.card / Fintype.card G :=
  quartetOccupancy_mean_factor_le d slot offset sites law 2 hDom

end HarmoniousTrees.Compact
