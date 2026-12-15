module

public import HarmoniousTrees.Compact.AffineChoices

@[expose] public section

/-! The four-step return and its three interior sites as integer affine forms. -/

namespace HarmoniousTrees.Compact

open scoped BigOperators

variable {Batch : Type*} [DecidableEq Batch]

inductive Interior where
  | first | middle | last
  deriving DecidableEq

instance : Fintype Interior where
  elems := {.first, .middle, .last}
  complete x := by cases x <;> simp

structure TwoDigitPath (digit : Batch → ℤ) where
  start : AffineForm Batch ℤ
  orientation : ℤ
  orientation_unit : orientation = 1 ∨ orientation = -1
  first : Batch
  second : Batch
  first_pos : 0 < digit first
  second_neg : digit second < 0
  start_even : ∀ x, start.coeff x % 2 = 0
  start_first_zero : start.coeff first = 0
  start_second_zero : start.coeff second = 0

namespace TwoDigitPath

variable {digit : Batch → ℤ} (p : TwoDigitPath digit)

omit [DecidableEq Batch] in
theorem first_ne_second : p.first ≠ p.second := by
  intro he
  have hp := p.first_pos
  have hn := p.second_neg
  rw [he] at hp
  omega

def finish : AffineForm Batch ℤ :=
  ⟨p.start.coeff, p.start.constant + p.orientation * (digit p.first + digit p.second)⟩

def site (position : Interior) : AffineForm Batch ℤ :=
  ⟨fun x => p.start.coeff x +
    (if position ≠ .last ∧ x = p.first then p.orientation else 0) +
    (if position ≠ .first ∧ x = p.second then p.orientation else 0),
  p.start.constant + if position = .last then p.orientation * digit p.first else 0⟩

theorem site_odd (position : Interior) (x : Batch) : (p.site position).coeff x % 2 = 1 ↔
    (position ≠ .last ∧ x = p.first) ∨ (position ≠ .first ∧ x = p.second) := by
  change (p.start.coeff x +
      (if position ≠ .last ∧ x = p.first then p.orientation else 0) +
      (if position ≠ .first ∧ x = p.second then p.orientation else 0)) % 2 = 1 ↔ _
  have hEven := p.start_even x
  by_cases hFirst : position ≠ .last ∧ x = p.first
  · have hSecond : ¬ (position ≠ .first ∧ x = p.second) :=
      fun h => p.first_ne_second (hFirst.2.symm.trans h.2)
    rw [ite_eq_left hFirst, ite_eq_right hSecond]
    apply iff_of_true _ (Or.inl hFirst)
    rcases p.orientation_unit with h | h <;> omega
  · by_cases hSecond : position ≠ .first ∧ x = p.second
    · rw [ite_eq_right hFirst, ite_eq_left hSecond]
      apply iff_of_true _ (Or.inr hSecond)
      rcases p.orientation_unit with h | h <;> omega
    · rw [ite_eq_right hFirst, ite_eq_right hSecond]
      simp [hEven, hFirst, hSecond]

theorem site_coeff_first (position : Interior) (h : position ≠ .last) :
    (p.site position).coeff p.first = p.orientation := by
  simp [site, h, p.start_first_zero, p.first_ne_second]

theorem site_coeff_second (position : Interior) (h : position ≠ .first) :
    (p.site position).coeff p.second = p.orientation := by
  simp [site, h, p.start_second_zero, p.first_ne_second.symm]

private theorem first_role {q : TwoDigitPath digit} {i j : Interior}
    (hEq : p.site i = q.site j) (hUses : i ≠ .last) : j ≠ .last ∧ p.first = q.first := by
  have h := (p.site_odd i p.first).mpr (Or.inl ⟨hUses, rfl⟩)
  rw [hEq] at h
  obtain hh | hh := (q.site_odd j p.first).mp h
  · exact hh
  · have hp := p.first_pos
    rw [hh.2] at hp
    have hq := q.second_neg
    omega

private theorem second_role {q : TwoDigitPath digit} {i j : Interior}
    (hEq : p.site i = q.site j) (hUses : i ≠ .first) : j ≠ .first ∧ p.second = q.second := by
  have h := (p.site_odd i p.second).mpr (Or.inr ⟨hUses, rfl⟩)
  rw [hEq] at h
  obtain hh | hh := (q.site_odd j p.second).mp h
  · have hp := p.second_neg
    rw [hh.2] at hp
    have hq := q.first_pos
    omega
  · exact hh

/-- Odd coefficients determine the position and orientation. Equality then
requires identical starts at the first two sites or identical ends at the last. -/
theorem site_equality {q : TwoDigitPath digit} {i j : Interior} (he : p.site i = q.site j) :
    i = j ∧ p.orientation = q.orientation ∧
      (i ≠ .last → p.start = q.start) ∧ (i = .last → p.finish = q.finish) := by
  have hFirst : i ≠ .last ↔ j ≠ .last := ⟨fun h => (p.first_role he h).1, fun h => (q.first_role he.symm h).1⟩
  have hSecond : i ≠ .first ↔ j ≠ .first :=
    ⟨fun h => (p.second_role he h).1, fun h => (q.second_role he.symm h).1⟩
  have hPos : i = j := by cases i <;> cases j <;> simp_all
  subst j
  have hA : ∀ h : i ≠ .last, p.first = q.first := fun h => (p.first_role he h).2
  have hB : ∀ h : i ≠ .first, p.second = q.second := fun h => (p.second_role he h).2
  have hSign : p.orientation = q.orientation := by
    by_cases hi : i = .last
    · have hn : i ≠ .first := by simp [hi]
      have hh := congrArg (fun f : AffineForm Batch ℤ => f.coeff p.second) he
      rw [p.site_coeff_second i hn, hB hn, q.site_coeff_second i hn] at hh
      exact hh
    · have hh := congrArg (fun f : AffineForm Batch ℤ => f.coeff p.first) he
      rw [p.site_coeff_first i hi, hA hi, q.site_coeff_first i hi] at hh
      exact hh
  have hCoeff : p.start.coeff = q.start.coeff := by
    funext x
    have hx := congrArg (fun f : AffineForm Batch ℤ => f.coeff x) he
    change (p.site i).coeff x = (q.site i).coeff x at hx
    cases i with
    | first => simp [site, hSign, hA (by decide)] at hx; exact hx
    | middle => simp [site, hSign, hA (by decide), hB (by decide)] at hx; exact hx
    | last => simp [site, hSign, hB (by decide)] at hx; exact hx
  refine ⟨rfl, hSign, fun hi => AffineForm.ext hCoeff ?_, fun hi => AffineForm.ext hCoeff ?_⟩
  · have hh := congrArg AffineForm.constant he
    simpa [site, hi] using hh
  · subst i
    have hh := congrArg AffineForm.constant he
    have hh' : p.start.constant + p.orientation * digit p.first =
        q.start.constant + q.orientation * digit q.first := by simpa [site] using hh
    have hb := hB (by decide)
    simp only [finish, mul_add, hSign, hb]
    rw [hSign] at hh'
    omega

/-- Distinct starts and distinct ends preclude all coincidence between
interior site forms of two-digit returns. -/
theorem site_forms_injective {Request : Type*} (paths : Request → TwoDigitPath digit)
    (hStart : Function.Injective (fun i => (paths i).start))
    (hFinish : Function.Injective (fun i => (paths i).finish)) :
    Function.Injective (fun i : Request × Interior => (paths i.1).site i.2) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ he
  obtain ⟨hij, _, h₁, h₂⟩ := (paths a).site_equality he
  apply Prod.ext _ hij
  by_cases hi : i = .last
  · exact hFinish (h₂ hi)
  · exact hStart (h₁ hi)

variable [Fintype Batch]

omit [DecidableEq Batch] in
theorem eval_finish (values : Batch → ℤ) :
    p.finish.eval values = p.start.eval values + p.orientation * (digit p.first + digit p.second) := by
  simp only [finish, AffineForm.eval]
  ring

theorem eval_site (values : Batch → ℤ) (i : Interior) :
    (p.site i).eval values = match i with
    | .first => p.start.eval values + p.orientation * values p.first
    | .middle => p.start.eval values + p.orientation * (values p.first + values p.second)
    | .last => p.finish.eval values + p.orientation * (values p.second - digit p.second) := by
  classical
  cases i <;> simp [site, ite_mul, add_mul, Finset.sum_add_distrib, AffineForm.eval, finish] <;> ring

/-- The algebra of the two-digit return as directed steps. -/
theorem return_steps (values : Batch → ℤ) :
    (p.site .first).eval values - p.start.eval values = p.orientation * values p.first ∧
    (p.site .middle).eval values - (p.site .first).eval values = p.orientation * values p.second ∧
    (p.site .last).eval values - (p.site .middle).eval values = p.orientation * (digit p.first - values p.first) ∧
    p.finish.eval values - (p.site .last).eval values = p.orientation * (digit p.second - values p.second) := by
  simp only [p.eval_site, p.eval_finish]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

end TwoDigitPath

end HarmoniousTrees.Compact
