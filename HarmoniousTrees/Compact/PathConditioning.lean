module

public import HarmoniousTrees.FiniteExpectations

@[expose] public section

/-! Conditioning two uniform-endpoint paths to meet and stay in the live graph. -/

namespace HarmoniousTrees.Compact

open DenseExact Finset
open scoped BigOperators

variable {A B V : Type*} [Fintype A] [Fintype B] [DecidableEq V]

theorem restricted_expect_formula (μ : FiniteLaw A) (E : A → Prop) [DecidablePred E]
    (hE : 0 < μ.probability E) (f : A → ℝ) :
    (μ.restrict E hE).expect (fun a => f a.val) =
      μ.expect (fun a => if E a then f a else 0) / μ.probability E := by
  unfold FiniteLaw.expect
  simp only [FiniteLaw.restrict, div_mul_eq_mul_div, ← sum_div, mul_ite, mul_zero, ← sum_filter]
  exact congrArg (fun x : ℝ => x / μ.probability E)
    (sum_subtype (univ.filter E) (fun a => by simp) (fun a => μ.weight a * f a)).symm

private theorem paired_restrict_expect_le (μ : FiniteLaw A) (ν : FiniteLaw B)
    (E : A × B → Prop) [DecidablePred E] (hE : 0 < (μ.pair ν).probability E)
    (F : A × B → Prop) [DecidablePred F] (hEF : ∀ a, E a → F a)
    (f : A × B → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ((μ.pair ν).restrict E hE).expect (fun a => f a.val) ≤
      (μ.pair ν).expect (fun a => if F a then f a else 0) / (μ.pair ν).probability E := by
  rw [restricted_expect_formula]
  apply div_le_div_of_nonneg_right _ hE.le
  apply FiniteLaw.expect_le
  intro a
  by_cases h : E a
  · simp [h, hEF a h]
  · split_ifs <;> simp_all

omit [DecidableEq V] in
private theorem pair_event_with_uniform_right (μ : FiniteLaw A) (ν : FiniteLaw B)
    (u : A → V) (v : B → V) (P : A → Prop) (c : ℝ)
    (hUniform : ∀ z, ν.probability (fun b => v b = z) = c) :
    (μ.pair ν).probability (fun p => u p.1 = v p.2 ∧ P p.1) = c * μ.probability P := by
  classical
  rw [FiniteLaw.pair_probability, FiniteLaw.probability, mul_sum]
  apply sum_congr rfl
  intro a _
  by_cases ha : P a
  · have hPr : ν.probability (fun b => u a = v b ∧ P a) = c := by
      simpa only [ha, and_true, eq_comm] using hUniform (u a)
    rw [hPr, ite_eq_left ha, mul_comm]
  · have hPr : ν.probability (fun b => u a = v b ∧ P a) = 0 := by
      simp [FiniteLaw.probability, ha]
    simp only [hPr, ite_eq_right ha, mul_zero]

private theorem pair_expect_with_uniform_right (μ : FiniteLaw A) (ν : FiniteLaw B)
    (u : A → V) (v : B → V) (f : A → ℝ) (c : ℝ)
    (hUniform : ∀ z, ν.probability (fun b => v b = z) = c) :
    (μ.pair ν).expect (fun p => if u p.1 = v p.2 then f p.1 else 0) = c * μ.expect f := by
  classical
  rw [FiniteLaw.expect_pair, show μ.expect f = ∑ a, μ.weight a * f a from rfl, mul_sum]
  apply sum_congr rfl
  intro a _
  have hInner : ν.expect (fun b => if u a = v b then f a else 0) =
      ν.probability (fun b => v b = u a) * f a := by
    rw [FiniteLaw.expect, FiniteLaw.probability, sum_mul]
    apply sum_congr rfl
    intro b _
    by_cases h : v b = u a
    · simp only [ite_eq_left h, ite_eq_left h.symm]
    · simp only [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero, zero_mul]
  change μ.weight a * ν.expect (fun b => if u a = v b then f a else 0) = _
  rw [hInner, hUniform]
  ring

private theorem pair_expect_swap (μ : FiniteLaw A) (ν : FiniteLaw B) (f : A × B → ℝ) :
    (μ.pair ν).expect f = (ν.pair μ).expect (fun p => f (p.2, p.1)) := by
  rw [μ.expect_pair ν f, ν.expect_pair μ (fun p => f (p.2, p.1))]
  simp only [FiniteLaw.expect, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun b _ => sum_congr rfl (fun a _ => by ring))

def JoinedPaths (u : A → V) (v : B → V) (liveA : A → Prop) (liveB : B → Prop) (p : A × B) : Prop :=
  u p.1 = v p.2 ∧ liveA p.1 ∧ liveB p.2

instance (u : A → V) (v : B → V) (liveA : A → Prop) (liveB : B → Prop)
    [DecidablePred liveA] [DecidablePred liveB] : DecidablePred (JoinedPaths u v liveA liveB) :=
  fun p => inferInstanceAs (Decidable (u p.1 = v p.2 ∧ liveA p.1 ∧ liveB p.2))

omit [DecidableEq V] in
private theorem joined_paths_probability_ge (μ : FiniteLaw A) (ν : FiniteLaw B)
    (u : A → V) (v : B → V) (liveA : A → Prop) (liveB : B → Prop)
    {c : ℝ} (hc : 0 ≤ c)
    (hUniformA : ∀ z, μ.probability (fun a => u a = z) = c)
    (hUniformB : ∀ z, ν.probability (fun b => v b = z) = c)
    (hBadA : μ.probability (fun a => ¬liveA a) ≤ 1 / 4)
    (hBadB : ν.probability (fun b => ¬liveB b) ≤ 1 / 4) :
    c / 2 ≤ (μ.pair ν).probability (JoinedPaths u v liveA liveB) := by
  let meet (p : A × B) := u p.1 = v p.2
  let good := JoinedPaths u v liveA liveB
  let badA (p : A × B) := meet p ∧ ¬liveA p.1
  let badB (p : A × B) := meet p ∧ ¬liveB p.2
  let pair := μ.pair ν
  have hMeet : pair.probability meet = c := by
    simpa only [and_true, FiniteLaw.probability_true, mul_one] using
      pair_event_with_uniform_right μ ν u v (fun _ => True) c hUniformB
  have h₁ : pair.probability badA = c * μ.probability (fun a => ¬liveA a) :=
    pair_event_with_uniform_right μ ν u v (fun a => ¬liveA a) c hUniformB
  have h₂ : pair.probability badB = c * ν.probability (fun b => ¬liveB b) := by
    change (μ.pair ν).probability badB = _
    rw [FiniteLaw.pair_swap_probability μ ν]
    have hf : (fun x : B × A => badB x.swap) = fun x => v x.1 = u x.2 ∧ ¬liveB x.1 := by
      funext x
      exact propext (and_congr_left (fun _ => eq_comm))
    rw [hf]
    exact pair_event_with_uniform_right ν μ v u (fun b => ¬liveB b) c hUniformA
  have hCover : pair.probability meet ≤ pair.probability good + pair.probability badA + pair.probability badB := by
    calc
      _ ≤ pair.probability (fun p => (good p ∨ badA p) ∨ badB p) := by
        apply FiniteLaw.probability_mono
        intro p hp
        by_cases ha : liveA p.1
        · by_cases hb : liveB p.2
          · exact Or.inl (Or.inl ⟨hp, ha, hb⟩)
          · exact Or.inr ⟨hp, hb⟩
        · exact Or.inl (Or.inr ⟨hp, ha⟩)
      _ ≤ _ := (pair.probability_or_le (fun p => good p ∨ badA p) badB).trans
        (add_le_add (pair.probability_or_le good badA) le_rfl)
  rw [hMeet, h₁, h₂] at hCover
  change c / 2 ≤ pair.probability good
  have ha := mul_le_mul_of_nonneg_left hBadA hc
  have hb := mul_le_mul_of_nonneg_left hBadB hc
  linarith

/-- A pair of independent paths with uniform endpoints can be conditioned to
meet and avoid deletions, at a factor of at most two in each marginal load. -/
theorem exists_joined_path_law (μ : FiniteLaw A) (ν : FiniteLaw B)
    (u : A → V) (v : B → V) (liveA : A → Prop) (liveB : B → Prop)
    [DecidablePred liveA] [DecidablePred liveB]
    {c : ℝ} (hc : 0 < c)
    (hUniformA : ∀ z, μ.probability (fun a => u a = z) = c)
    (hUniformB : ∀ z, ν.probability (fun b => v b = z) = c)
    (hBadA : μ.probability (fun a => ¬liveA a) ≤ 1 / 4)
    (hBadB : ν.probability (fun b => ¬liveB b) ≤ 1 / 4) :
    ∃ law : FiniteLaw {p // JoinedPaths u v liveA liveB p},
      (∀ f : A → ℝ, (∀ a, 0 ≤ f a) → law.expect (fun p => f p.val.1) ≤ 2 * μ.expect f) ∧
      (∀ g : B → ℝ, (∀ b, 0 ≤ g b) → law.expect (fun p => g p.val.2) ≤ 2 * ν.expect g) := by
  let meet (p : A × B) := u p.1 = v p.2
  let good := JoinedPaths u v liveA liveB
  let pair := μ.pair ν
  have hGood : c / 2 ≤ pair.probability good :=
    joined_paths_probability_ge μ ν u v liveA liveB hc.le hUniformA hUniformB hBadA hBadB
  have hPos : 0 < pair.probability good := (half_pos hc).trans_le hGood
  have hDivide (x : ℝ) (hx : 0 ≤ x) : c * x / pair.probability good ≤ 2 * x := by
    apply (div_le_iff₀ hPos).mpr
    have h := mul_le_mul_of_nonneg_right hGood (show 0 ≤ 2 * x by positivity)
    linarith
  let law := pair.restrict good hPos
  refine ⟨law, ?_, ?_⟩
  · intro f hf
    have hBound := paired_restrict_expect_le μ ν good hPos meet (fun p hp => hp.1) (fun p => f p.1)
      (fun p => hf p.1)
    have hMass := pair_expect_with_uniform_right μ ν u v f c hUniformB
    change pair.expect (fun p => if meet p then f p.1 else 0) = _ at hMass
    rw [hMass] at hBound
    exact hBound.trans (hDivide _ (by simpa using μ.expect_le hf))
  · intro g hg
    have hBound := paired_restrict_expect_le μ ν good hPos meet (fun p hp => hp.1) (fun p => g p.2)
      (fun p => hg p.2)
    have hMass : pair.expect (fun p => if meet p then g p.2 else 0) = c * ν.expect g := by
      change (μ.pair ν).expect _ = _
      rw [pair_expect_swap μ ν]
      have hf : (fun x : B × A => if meet (x.2, x.1) then g x.1 else 0) =
          (fun x : B × A => if v x.1 = u x.2 then g x.1 else 0) := by
        funext x
        change (if u x.2 = v x.1 then _ else _) = _
        by_cases hx : u x.2 = v x.1
        · simp only [ite_eq_left hx, ite_eq_left hx.symm]
        · simp only [ite_eq_right hx, ite_eq_right (Ne.symm hx)]
      rw [hf]
      exact pair_expect_with_uniform_right ν μ v u g c hUniformA
    rw [hMass] at hBound
    exact hBound.trans (hDivide _ (by simpa using ν.expect_le hg))

end HarmoniousTrees.Compact
