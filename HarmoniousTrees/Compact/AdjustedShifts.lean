module

public import HarmoniousTrees.Compact.AuxiliaryWalk

@[expose] public section

/-! Extending an exceptional-child arrow adds `Q` to its displacement. The
total number of such extensions controls the extra auxiliary-walk cost. -/

namespace HarmoniousTrees.Compact

def adjustedShift (Q : ℤ) (arrow : ℤ × Bool) : ℤ :=
  arrow.1 + if arrow.2 then Q else 0

theorem adjustedShift_bounds {Q guard p : ℤ} (hQ : 0 < Q) (hGuard : 0 < guard)
    (hMagnitude : |p| ≤ Q) (hAllowed : AllowedShift guard p) (extended : Bool)
    (hExt : extended = true → -Q < p) :
    AllowedShift guard (adjustedShift Q (p, extended)) ∧ |adjustedShift Q (p, extended)| ≤ 2 * Q := by
  obtain ⟨hn, hLower⟩ := hAllowed
  obtain ⟨hLo, hHi⟩ := abs_le.mp hMagnitude
  cases extended with
  | false =>
    simpa only [adjustedShift, Bool.false_eq_true, ite_false, add_zero] using
      (show AllowedShift guard p ∧ |p| ≤ 2 * Q from ⟨⟨hn, hLower⟩, hMagnitude.trans (by omega)⟩)
  | true =>
    have hStrict := hExt rfl
    simp only [adjustedShift, ite_true, AllowedShift, abs_le]
    omega

theorem adjustedShift_sum (Q : ℤ) (arrows : List (ℤ × Bool)) :
    (arrows.map (adjustedShift Q)).sum = (arrows.map Prod.fst).sum + Q * (arrows.countP Prod.snd : ℕ) := by
  induction arrows with
  | nil => simp
  | cons arrow arrows ih =>
    obtain ⟨p, flag⟩ := arrow
    cases flag <;> simp [adjustedShift, ih, Nat.cast_add] <;> ring

theorem adjustedShift_sum_le {Q before : ℤ} (hQ : 0 ≤ Q) {B : ℕ} (arrows : List (ℤ × Bool))
    (hSum : (arrows.map Prod.fst).sum ≤ before) (hExceptions : arrows.countP Prod.snd ≤ 3 * B) :
    (arrows.map (adjustedShift Q)).sum ≤ before + Q * (3 * B : ℕ) := by
  rw [adjustedShift_sum]
  exact add_le_add hSum (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hExceptions) hQ)

end HarmoniousTrees.Compact
