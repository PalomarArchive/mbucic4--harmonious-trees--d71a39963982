module

public import HarmoniousTrees.Compact.DenseEnergy
public import HarmoniousTrees.Compact.DenseScales
public import HarmoniousTrees.WeightedGreedyIteration

@[expose] public section

/-! The compact dense approximate matching, including distinct labelled occurrences. -/

open Finset Filter
open scoped BigOperators ZMod

namespace HarmoniousTrees.CompactDense

open WeightedGreedy

variable {n s : ℕ} [NeZero n]

noncomputable section

structure PairMatching (w : Fin s → ZMod n) (V C : Finset (ZMod n)) (P : Finset (Fin s × ZMod n)) : Prop where
  edges : P ⊆ goodPairs w V C
  occurrences : Set.InjOn Prod.fst (P : Set (Fin s × ZMod n))
  rows : Set.InjOn Prod.snd (P : Set (Fin s × ZMod n))
  colours : Set.InjOn (fun p => w p.1+p.2) (P : Set (Fin s × ZMod n))

theorem supportedMatching_to_pairs (w : Fin s → ZMod n) (V C : Finset (ZMod n))
    {M : Finset (Edge (Occurrence s (ZMod n)))} (hM : (weightedState w V C).SupportedMatching M) :
    ∃ P : Finset (Fin s × ZMod n), PairMatching w V C P ∧ P.card = M.card := by
  let P := (goodPairs w V C).filter (fun p => candidate w p ∈ M)
  have hImage : P.image (candidate w) = M := by
    ext e
    constructor
    · rintro h
      obtain ⟨p, hp, rfl⟩ := mem_image.1 h
      exact (mem_filter.1 hp).2
    · intro he
      obtain ⟨p, hp, rfl⟩ := positive_weight_iff.1 (hM.positive e he)
      exact mem_image.2 ⟨p, mem_filter.2 ⟨hp, he⟩, rfl⟩
  have hInj (i : Fin 3) : Set.InjOn (fun p => candidate w p i) (P : Set (Fin s × ZMod n)) := by
    intro a ha b hb h
    exact candidate_injective w (hM.distinct i (mem_filter.1 ha).2 (mem_filter.1 hb).2 h)
  refine ⟨P, ⟨filter_subset _ _, ?_, ?_, ?_⟩, ?_⟩
  · intro a ha b hb h
    exact hInj 0 ha hb (congrArg Sum.inl h)
  · intro a ha b hb h
    exact hInj 1 ha hb (congrArg Sum.inr h)
  · intro a ha b hb h
    exact hInj 2 ha hb (congrArg Sum.inr h)
  rw [← hImage, card_image_of_injective _ (candidate_injective w)]

/-- The compact approximate matching under its explicit finite-scale inequality. -/
theorem denseApprox_of_threshold (w : Fin s → ZMod n) {V C : Finset (ZMod n)}
    (hV : V.card = s) (hC : C.card = s) {r cutoff : ℕ} (hr : 1 ≤ r) (hCut : 0 < cutoff) (hCS : cutoff ≤ s)
    (hMultiplicity : ∀ x, multiplicity w x ≤ r) {B : ℝ}
    (hFourV : ∀ k ≠ 0, ‖𝓕 (fun x => (indicator V x : ℂ)) k‖ ≤ B)
    (hFourC : ∀ k ≠ 0, ‖𝓕 (fun x => (indicator C x : ℂ)) k‖ ≤ B)
    (hThreshold : ((s : ℝ)/(cutoff : ℝ))^13 *
      (3*B^2*(r : ℝ)/(targetDegree n s)^2 + 100*r/targetDegree n s) ≤ 1/2) :
    ∃ P : Finset (Fin s × ZMod n), PairMatching w V C P ∧ P.card = s-cutoff := by
  let A := weightedState w V C
  let D := targetDegree n s
  have hSN : s ≤ n := by
    have h := card_le_card (subset_univ V)
    rw [card_univ, ZMod.card] at h
    exact hV ▸ h
  have hS : 0 < (s : ℝ) := by exact_mod_cast hCut.trans_le hCS
  have hN : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hD : 0 < D := by unfold D targetDegree; positivity
  have hParts i := weightedState_parts_card w hV hC i
  have hCode := weightedState_codegree_bound w V C hr hMultiplicity
  have hZ : A.error D ≤ 3*B^2*(r : ℝ)*(s : ℝ) := weightedState_error_le w hV hC hMultiplicity hFourV hFourC
  have hScale : A.error D/((s : ℝ)*D^2) ≤ 3*B^2*(r : ℝ)/D^2 := by
    have h := div_le_div_of_nonneg_right hZ (show 0 ≤ (s : ℝ)*D^2 by positivity)
    convert h using 1
    field_simp [hS.ne', hD.ne']
  have hInit : ((s : ℝ)/(cutoff : ℝ))^13 * (A.error D/((s : ℝ)*D^2) + 100*r/D) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (add_le_add hScale le_rfl) (by positivity)).trans hThreshold
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨M, hM, hMcard⟩ := A.greedy_to_cutoff_normalized hCut hCS hSN hParts hr' hCode hInit
  obtain ⟨P, hP, hPcard⟩ := supportedMatching_to_pairs w V C hM
  exact ⟨P, hP, hPcard.trans hMcard⟩

/-- Compact Lemma dense-approx, for arbitrary cyclic moduli and occurrence labels. -/
theorem eventually_denseApprox {δ : ℝ} (hδ : 0 < δ) (hδUpper : δ ≤ 1/100) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n], ∀ {s r : ℕ} (w : Fin s → ZMod n) (V C : Finset (ZMod n)),
      V.card = s → C.card = s → (n : ℝ)/(denseDegreeCutoff n δ : ℝ)^2 ≤ s →
      1 ≤ r → (r : ℝ) ≤ (n : ℝ)^(1-50*δ) → (∀ x, multiplicity w x ≤ r) →
      (∀ k ≠ 0, ‖𝓕 (fun x => (indicator V x : ℂ)) k‖ ≤ (n : ℝ)^(1/2+δ)) →
      (∀ k ≠ 0, ‖𝓕 (fun x => (indicator C x : ℂ)) k‖ ≤ (n : ℝ)^(1/2+δ)) →
      ∃ P : Finset (Fin s × ZMod n), PairMatching w V C P ∧ ((s-P.card : ℕ) : ℝ) ≤ (s : ℝ)*(n : ℝ)^(-δ) := by
  filter_upwards [eventually_denseApprox_scales hδ hδUpper] with n hScale
  intro hn s r w V C hV hC hSize hr hR hMultiplicity hFV hFC
  obtain ⟨hCut, hCS, hThreshold⟩ := hScale s r hSize hR
  obtain ⟨P, hP, hCard⟩ := denseApprox_of_threshold w hV hC hr hCut hCS hMultiplicity hFV hFC hThreshold
  have hMissing : s-P.card = denseApproxCutoff n s δ := by omega
  exact ⟨P, hP, by
    rw [hMissing]
    exact Nat.floor_le (by positivity)⟩

end

end HarmoniousTrees.CompactDense
