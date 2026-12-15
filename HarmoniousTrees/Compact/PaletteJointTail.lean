module

public import HarmoniousTrees.Compact.AdaptiveTail

@[expose] public section

/-! Simultaneous occupancy and weighted incidence bounds from one exposure history. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact

variable {A C B : Type*} [Fintype A] [Fintype C] [Fintype B]

omit [Fintype A] in
private theorem historyScore_prefix_le
    (increment : ∀ j, (Fin j → A) → A → ℝ) (hNonneg : ∀ j h a, 0 ≤ increment j h a)
    {n : ℕ} (history : Fin n → A) {i : ℕ} (hi : i ≤ n) :
    historyScore increment i (fun j => history (Fin.castLE hi j)) ≤ historyScore increment n history := by
  induction n generalizing i with
  | zero =>
    have h : i = 0 := by omega
    subst i
    exact le_rfl
  | succ n ih =>
    by_cases he : i = n + 1
    · subst i
      exact le_rfl
    · have h₀ : i ≤ n := by omega
      exact (ih (Fin.init history) h₀).trans
        (le_add_of_nonneg_right (hNonneg n (Fin.init history) (history (Fin.last n))))

private theorem supportedHistory_prefix
    (next : ∀ j, (Fin j → A) → FiniteLaw A) {n : ℕ} (history : Fin n → A)
    (hSupport : supportedHistory next n history) {i : ℕ} (hi : i ≤ n) :
    supportedHistory next i (fun j => history (Fin.castLE hi j)) := by
  induction n generalizing i with
  | zero =>
    have h : i = 0 := by omega
    subst i
    trivial
  | succ n ih =>
    by_cases he : i = n + 1
    · subst i
      exact hSupport
    · exact ih (Fin.init history) hSupport.1 (by omega)

theorem exists_history_with_guarded_palette_bounds
    (next : ∀ j, (Fin j → A) → FiniteLaw A)
    (prelim : C → ∀ j, (Fin j → A) → A → ℝ)
    (pairs : B → ∀ j, (Fin j → A) → A → ℝ)
    (preMean : C → ℕ → ℝ) (pairMean : B → ℕ → ℝ)
    (preCap : C → ℝ) (pairCap : B → ℝ)
    (hPreCap : ∀ c, 0 < preCap c) (hPairCap : ∀ b, 0 < pairCap b)
    (failPre : C → ℝ) (failPair : B → ℝ) (k : ℕ)
    {w : ℝ} (hw : 0 < w) (hLog : 1 ≤ Real.log w)
    (hFail : (∑ c, Real.exp (-failPre c)) + ∑ b, Real.exp (-failPair b) < 1)
    (hRange : ∀ c j h a, 0 ≤ prelim c j h a ∧ prelim c j h a ≤ preCap c)
    (hPreMean : ∀ c j h, (next j h).expect (prelim c j h) ≤ preMean c j)
    (hPreNonneg : ∀ c j, 0 ≤ preMean c j) (hPairNonneg : ∀ b j, 0 ≤ pairMean b j) :
    let threshold (c : C) := w * (∑ j ∈ range k, preMean c j) + failPre c * preCap c / Real.log w
    let good (j : ℕ) (h : Fin j → A) :=
      j < k ∧ supportedHistory next j h ∧ ∀ c, historyScore (prelim c) j h ≤ threshold c
    (∀ b j h a, good j h → 0 ≤ pairs b j h a ∧ pairs b j h a ≤ pairCap b) →
    (∀ b j h, good j h → (next j h).expect (pairs b j h) ≤ pairMean b j) →
    ∃ history : Fin k → A, supportedHistory next k history ∧
      (∀ c, historyScore (prelim c) k history < threshold c) ∧
      ∀ b, historyScore (pairs b) k history <
        w * (∑ j ∈ range k, pairMean b j) + failPair b * pairCap b / Real.log w := by
  classical
  intro threshold good hPairRange hPairMean
  let guarded (b : B) := guardedHistoryIncrement good (pairs b)
  let all : C ⊕ B → ∀ j, (Fin j → A) → A → ℝ := Sum.elim prelim guarded
  let mean : C ⊕ B → ℕ → ℝ := Sum.elim preMean pairMean
  let cap : C ⊕ B → ℝ := Sum.elim preCap pairCap
  let fail : C ⊕ B → ℝ := Sum.elim failPre failPair
  have hAllRange : ∀ c j h a, 0 ≤ all c j h a ∧ all c j h a ≤ cap c := by
    intro c j h a
    cases c with
    | inl c => exact hRange c j h a
    | inr b =>
      change 0 ≤ guarded b j h a ∧ guarded b j h a ≤ pairCap b
      simp only [guarded, guardedHistoryIncrement]
      split_ifs with hg
      · exact hPairRange b j h a hg
      · exact ⟨le_rfl, (hPairCap b).le⟩
  have hAllMean : ∀ c j h, (next j h).expect (all c j h) ≤ mean c j := by
    intro c j h
    cases c with
    | inl c => exact hPreMean c j h
    | inr b =>
      exact guardedHistoryIncrement_mean_le next good (pairs b) (pairMean b)
        (hPairNonneg b) (hPairMean b) j h
  have hCap : ∀ c, 0 < cap c := Sum.rec hPreCap hPairCap
  have hNonneg : ∀ c j, 0 ≤ mean c j := Sum.rec hPreNonneg hPairNonneg
  have hAllFail : (∑ c, Real.exp (-fail c)) < 1 := by
    rw [Fintype.sum_sum_type]
    exact hFail
  obtain ⟨history, hSupport, hScore⟩ := exists_history_palette_bounds_varying next all mean
    cap hCap hw hLog hAllRange hAllMean hNonneg k fail hAllFail
  have hPre (c : C) : historyScore (prelim c) k history < threshold c := hScore (.inl c)
  refine ⟨history, hSupport, hPre, fun b => ?_⟩
  have hGood : ∀ i (hi : i < k), good i (fun j => history (Fin.castLE hi.le j)) := by
    intro i hi
    refine ⟨hi, supportedHistory_prefix next history hSupport hi.le, fun c => ?_⟩
    exact (historyScore_prefix_le (prelim c) (fun j h a => (hRange c j h a).1) history hi.le).trans
      (hPre c).le
  have hb : historyScore (guarded b) k history <
      w * (∑ j ∈ range k, pairMean b j) + failPair b * pairCap b / Real.log w := hScore (.inr b)
  rw [show guarded b = guardedHistoryIncrement good (pairs b) from rfl,
    historyScore_guarded_eq good (pairs b) k history hGood] at hb
  exact hb

end HarmoniousTrees.Compact
