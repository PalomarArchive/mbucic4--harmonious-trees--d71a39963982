module

public import HarmoniousTrees.Compact.ReturnExclusions
public import Mathlib.Data.Int.Interval

@[expose] public section

/-! Choose the common batch magnitudes so earlier sites and all return sites
evaluate to distinct integers. -/

namespace HarmoniousTrees.Compact

open scoped BigOperators

variable {Batch Req Old : Type*} [DecidableEq Batch]

inductive EarlierSite (Batch : Type*) where
  | constant (value : ℤ)
  | provider (batch : Batch) (slope : ℤ) (shifted : Bool) (neighbour : ℤ)

def EarlierSite.form (digit : Batch → ℤ) : EarlierSite Batch → AffineForm Batch ℤ
  | .constant z => ⟨0, z⟩
  | .provider b s t n => providerForm digit b s t n

def EarlierSite.valid (Q : ℤ) : EarlierSite Batch → Prop
  | .constant _ => True
  | .provider _ s _ n => (s = 1 ∨ s = -1 ∨ s = 2 ∨ s = -2) ∧ |10 * n| ≤ Q

theorem EarlierSite.form_injective_on {digit : Batch → ℤ} {Q : ℤ} (hQ : 0 < Q)
    (hDigits : ∀ b, 3 * Q ≤ |digit b|) :
    Set.InjOn (EarlierSite.form digit) {x | x.valid Q} := by
  intro left ha right hb he
  cases left with
  | constant x =>
    cases right with
    | constant y =>
      exact congrArg EarlierSite.constant (congrArg AffineForm.constant he)
    | provider d v t y =>
      have h := congrArg (fun f : AffineForm Batch ℤ => f.coeff d) he
      have hZero : 0 = v := by simpa [EarlierSite.form, providerForm, singleAxis] using h
      have hh : v = 1 ∨ v = -1 ∨ v = 2 ∨ v = -2 := hb.1
      omega
  | provider b u s x =>
    cases right with
    | constant y =>
      have h := congrArg (fun f : AffineForm Batch ℤ => f.coeff b) he
      have hZero : u = 0 := by simpa [EarlierSite.form, providerForm, singleAxis] using h
      have hh : u = 1 ∨ u = -1 ∨ u = 2 ∨ u = -2 := ha.1
      omega
    | provider d v t y =>
      have hu : u ≠ 0 := by have hh : u = 1 ∨ u = -1 ∨ u = 2 ∨ u = -2 := ha.1; omega
      have hv : v ≠ 0 := by have hh : v = 1 ∨ v = -1 ∨ v = 2 ∨ v = -2 := hb.1; omega
      obtain ⟨rfl, rfl, rfl, rfl⟩ := providerForms_eq hQ hu hv (hDigits b) ha.2 hb.2 he
      rfl

private theorem provider_even {digit : Batch → ℤ} (b : Batch) (u : ℤ) (shifted : Bool) (neighbour : ℤ)
    (h : u = 2 ∨ u = -2) : ∀ x, (providerForm digit b u shifted neighbour).coeff x % 2 = 0 := by
  intro x
  rcases h with rfl | rfl <;> by_cases hx : x = b <;> simp [providerForm, singleAxis, hx]

def layoutForm {digit : Batch → ℤ} (old : Old → EarlierSite Batch) (paths : Req → TwoDigitPath digit) :
    Old ⊕ (Req × Interior) → AffineForm Batch ℤ :=
  Sum.elim (fun x => (old x).form digit) (fun x => (paths x.1).site x.2)

/-- Earlier sites and return sites are syntactically distinct. For the
nontrivial first and last comparisons, only the stated constant-neighbour
exclusion is needed; the digit-sized offsets cannot cause a collision. -/
theorem layoutForm_injective {digit : Batch → ℤ} {Q : ℤ} (hQ : 0 < Q)
    (hDigits : ∀ b, 3 * Q ≤ |digit b| ∧ |digit b| ≤ 6 * Q)
    (old : Old → EarlierSite Batch) (paths : Req → TwoDigitPath digit)
    (hOldInj : Function.Injective old) (hOldValid : ∀ x, (old x).valid Q)
    (hStartInj : Function.Injective (fun r => (paths r).start))
    (hEndInj : Function.Injective (fun r => (paths r).finish))
    (hStartSize : ∀ r, (paths r).start.coeff = 0 →
      |(paths r).start.constant| ≤ 2 * Q ∨ (paths r).start.constant ≤ -40 * Q)
    (hEndSize : ∀ r, (paths r).start.coeff = 0 →
      |(paths r).finish.constant| ≤ 2 * Q ∨ (paths r).finish.constant ≤ -40 * Q)
    (hStartProtect : ∀ r o b s t n, old o = .provider b s t n → (s = 1 ∨ s = -1) →
      b = (paths r).first → (paths r).start.coeff = 0 → (paths r).start.constant ≠ n)
    (hEndProtect : ∀ r o b s t n, old o = .provider b s t n → (s = 1 ∨ s = -1) →
      b = (paths r).second → (paths r).start.coeff = 0 → (paths r).finish.constant ≠ n) :
    Function.Injective (layoutForm old paths) := by
  have hCross (r : Req) (i : Interior) (o : Old) : (paths r).site i ≠ (old o).form digit := by
    cases ho : old o with
    | constant z =>
      exact (paths r).site_ne_even i (by simp [EarlierSite.form])
    | provider b u t n =>
      have hv := hOldValid o
      rw [ho] at hv
      obtain ⟨hu, hN⟩ := hv
      by_cases hUnit : u = 1 ∨ u = -1
      · exact (paths r).site_ne_provider hQ hUnit (hDigits b).1 (hDigits b).2 hN (hStartSize r) (hEndSize r)
          (hStartProtect r o b u t n ho hUnit) (hEndProtect r o b u t n ho hUnit)
      · have hDouble : u = 2 ∨ u = -2 := by tauto
        exact (paths r).site_ne_even i (provider_even b u t n hDouble)
  rintro (a | a) (b | b) he
  · exact congrArg Sum.inl (hOldInj (EarlierSite.form_injective_on hQ (fun b => (hDigits b).1)
      (hOldValid a) (hOldValid b) he))
  · exact (hCross b.1 b.2 a he.symm).elim
  · exact (hCross a.1 a.2 b he).elim
  · exact congrArg Sum.inr (TwoDigitPath.site_forms_injective paths hStartInj hEndInj he)

variable [Fintype Batch] [Fintype Req] [Fintype Old]

/-- After distinctness as forms is checked, choose all batch variables at
once in `[8Q,9Q]`. The degree budget charges each variable only for pairs
of forms in which it occurs. -/
theorem choose_layout_values {digit : Batch → ℤ} {Q : ℤ} (hQ : 0 < Q)
    (old : Old → EarlierSite Batch) (paths : Req → TwoDigitPath digit)
    (hInjective : Function.Injective (layoutForm old paths))
    (hBudget : ∀ b : Batch, 2 * ((Finset.univ : Finset (Old ⊕ (Req × Interior))).filter
        (fun s => b ∈ (layoutForm old paths s).support)).card * Fintype.card (Old ⊕ (Req × Interior)) < Q.toNat + 1) :
    ∃ values : Batch → ℤ, (∀ b, values b ∈ Set.Icc (8 * Q) (9 * Q)) ∧
      Function.Injective (fun s => (layoutForm old paths s).eval values) := by
  classical
  let interval := Finset.Icc (8 * Q) (9 * Q)
  have hCard : interval.card = Q.toNat + 1 := by
    rw [show interval = Finset.Icc (8 * Q) (9 * Q) from rfl, Int.card_Icc]
    omega
  obtain ⟨values, hOptions, hSafe⟩ := exists_distinct_affine_values Finset.univ (layoutForm old paths)
    (fun _ => interval) hInjective.injOn (fun b => by simpa only [Finset.card_univ, hCard] using hBudget b)
  exact ⟨values, fun b => Finset.mem_Icc.mp (hOptions b), fun _ _ he => hSafe (Finset.mem_univ _) (Finset.mem_univ _) he⟩

end HarmoniousTrees.Compact
