module

public import HarmoniousTrees.Compact.ReturnForms
public import Mathlib.Data.List.Perm.Basic

@[expose] public section

/-! Each pair of opposite returns consumes one leaf at both parents of
each provider pair. Replacing a return adds the same three sites to rows
and colours, with the original endpoints in their directed roles. -/

namespace HarmoniousTrees.Compact

variable {Batch : Type*} [DecidableEq Batch] [Fintype Batch] {digit : Batch → ℤ}

namespace TwoDigitPath

def internalSites (p : TwoDigitPath digit) (values : Batch → ℤ) : List ℤ :=
  [(p.site .first).eval values, (p.site .middle).eval values, (p.site .last).eval values]

def returnArrows (p : TwoDigitPath digit) (values : Batch → ℤ) : List (ℤ × ℤ) :=
  [((p.site .first).eval values, p.start.eval values),
    ((p.site .middle).eval values, (p.site .first).eval values),
    ((p.site .last).eval values, (p.site .middle).eval values),
    (p.finish.eval values, (p.site .last).eval values)]

@[simp] theorem returnArrows_rows (p : TwoDigitPath digit) (values : Batch → ℤ) :
    (p.returnArrows values).map Prod.fst = p.internalSites values ++ [p.finish.eval values] := rfl

@[simp] theorem returnArrows_cols (p : TwoDigitPath digit) (values : Batch → ℤ) :
    (p.returnArrows values).map Prod.snd = p.start.eval values :: p.internalSites values := rfl

theorem returnArrows_shifts (p : TwoDigitPath digit) (values : Batch → ℤ) :
    (p.returnArrows values).map (fun a => a.2 - a.1) =
      [-(p.orientation * values p.first), -(p.orientation * values p.second),
        p.orientation * (values p.first - digit p.first), p.orientation * (values p.second - digit p.second)] := by
  obtain ⟨ha, hb, hc, hd⟩ := p.return_steps values
  have hA : p.start.eval values - (p.site .first).eval values = -(p.orientation * values p.first) := by omega
  have hB : (p.site .first).eval values - (p.site .middle).eval values = -(p.orientation * values p.second) := by omega
  have hC : (p.site .middle).eval values - (p.site .last).eval values =
      p.orientation * (values p.first - digit p.first) := by rw [mul_sub] at hc ⊢; omega
  have hD : (p.site .last).eval values - p.finish.eval values =
      p.orientation * (values p.second - digit p.second) := by rw [mul_sub] at hd ⊢; omega
  simp [returnArrows, hA, hB, hC, hD]

private theorem perm_reorder_opposite (r u b c : ℤ) :
    [r, u, b, c, -r, -u, -b, -c].Perm [r, -r, b, -b, u, -u, c, -c] := by
  have h₁ : [u, b, c, -r, -u, -b, -c].Perm [-r, u, b, c, -u, -b, -c] := by
    exact List.perm_middle (a := -r) (l₁ := [u, b, c]) (l₂ := [-u, -b, -c])
  have h₂ : [u, b, c, -u, -b, -c].Perm [b, u, c, -u, -b, -c] := List.Perm.swap b u _
  have h₃ : [u, c, -u, -b, -c].Perm [-b, u, c, -u, -c] :=
    List.perm_middle (a := -b) (l₁ := [u, c, -u]) (l₂ := [-c])
  have h₄ : [c, -u, -c].Perm [-u, c, -c] := List.Perm.swap (-u) c _
  exact (h₁.trans (((h₂.trans (h₃.cons b)).trans ((h₄.cons u).cons (-b) |>.cons b)).cons (-r))).cons r

/-- Both orientations of the return require one leaf at each of the two
opposite parents for both digits, including the shifted provider pair. -/
theorem returnPair_shifts (p q : TwoDigitPath digit) (values : Batch → ℤ)
    (hFirst : p.first = q.first) (hSecond : p.second = q.second) (hOpposite : q.orientation = -p.orientation) :
    ((p.returnArrows values ++ q.returnArrows values).map (fun a => a.2 - a.1)).Perm
      [values p.first, -values p.first, values p.first - digit p.first, -(values p.first - digit p.first),
        values p.second, -values p.second, values p.second - digit p.second, -(values p.second - digit p.second)] := by
  rw [List.map_append, returnArrows_shifts, returnArrows_shifts, ← hFirst, ← hSecond, hOpposite]
  rcases p.orientation_unit with h | h
  · rw [h]
    simp only [one_mul, neg_one_mul, neg_neg, List.cons_append, List.nil_append]
    have permuted := perm_reorder_opposite (-values p.first) (-values p.second)
      (values p.first - digit p.first) (values p.second - digit p.second)
    simp only [neg_neg] at permuted
    refine permuted.trans ?_
    exact (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _ |>.cons _ |>.cons _ |>.cons _)
  · rw [h]
    simp only [one_mul, neg_one_mul, neg_neg, List.cons_append, List.nil_append]
    have permuted := perm_reorder_opposite (values p.first) (values p.second)
      (-(values p.first - digit p.first)) (-(values p.second - digit p.second))
    simp only [neg_neg] at permuted
    refine permuted.trans ?_
    exact ((List.Perm.swap _ _ _).cons _ |>.cons _).trans
      ((List.Perm.swap _ _ _).cons _ |>.cons _ |>.cons _ |>.cons _ |>.cons _ |>.cons _)

/-- The first two interior sites are within `18Q` of their start, and
the last is within `13Q` of its end. -/
theorem interior_near_endpoints (p : TwoDigitPath digit) (values : Batch → ℤ) {Q : ℤ}
    (hValues : ∀ b, values b ∈ Set.Icc (8 * Q) (9 * Q))
    (hDigit : -(4 * Q) ≤ digit p.second ∧ digit p.second ≤ -(3 * Q)) :
    |(p.site .first).eval values - p.start.eval values| ≤ 18 * Q ∧
    |(p.site .middle).eval values - p.start.eval values| ≤ 18 * Q ∧
    |(p.site .last).eval values - p.finish.eval values| ≤ 13 * Q := by
  have hU := hValues p.first
  have hV := hValues p.second
  simp only [Set.mem_Icc] at hU hV
  simp only [eval_site]
  rw [abs_le, abs_le, abs_le]
  rcases p.orientation_unit with h | h <;> rw [h] <;> simp only [one_mul, neg_one_mul] <;> omega

theorem interior_in_reservoir_interval (p : TwoDigitPath digit) (values : Batch → ℤ) {Q W : ℤ}
    (hQ : 0 < Q) (hValues : ∀ b, values b ∈ Set.Icc (8 * Q) (9 * Q))
    (hDigit : -(4 * Q) ≤ digit p.second ∧ digit p.second ≤ -(3 * Q))
    (hStart : p.start.eval values ∈ Set.Icc (W + 20 * Q) (27 * Q))
    (hFinish : p.finish.eval values ∈ Set.Icc (W + 20 * Q) (27 * Q)) :
    ∀ x ∈ p.internalSites values, x ∈ Set.Icc (W + 2 * Q) (45 * Q) := by
  obtain ⟨hA, hB, hC⟩ := p.interior_near_endpoints values hValues hDigit
  obtain ⟨hSL, hSU⟩ := hStart
  obtain ⟨hFL, hFU⟩ := hFinish
  intro x hx
  simp only [internalSites, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h := abs_le.mp hA
    exact ⟨by omega, by omega⟩
  · have h := abs_le.mp hB
    exact ⟨by omega, by omega⟩
  · have h := abs_le.mp hC
    exact ⟨by omega, by omega⟩

end TwoDigitPath

end HarmoniousTrees.Compact
