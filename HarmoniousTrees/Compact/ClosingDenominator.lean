module

public import HarmoniousTrees.Compact.OrdinaryClosing
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-! Scale once per layer to close integral forests when only the zero hub
is available. -/

namespace HarmoniousTrees.Compact

open RootedChains TwoRootedChains ClosingLayout

theorem raw_output_offset_dvd {m : ℤ} {assigned shifts : List RawRow} {input : RawRow}
    (h : RawEarlier assigned input shifts) (hi : m ∣ input.offset)
    (hs : ∀ r ∈ assigned, m ∣ r.offset) :
    m ∣ (output rawAdd input shifts).offset := by
  induction shifts generalizing assigned input with
  | nil => exact hi
  | cons r rest ih =>
    apply ih h.2 (dvd_add hi (hs r h.1))
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hi
    · exact hs u hu

theorem integer_output_dvd {m start : ℤ} {shifts : List ℤ}
    (hStart : m ∣ start) (hShifts : ∀ d ∈ shifts, m ∣ d) :
    m ∣ output Int.add start shifts := by
  induction shifts generalizing start with
  | nil => exact hStart
  | cons d rest ih =>
    exact ih (dvd_add hStart (hShifts d List.mem_cons_self))
      (fun a ha => hShifts a (List.mem_cons_of_mem _ ha))

/-- If all groups at one layer have terminal denominator at most `D`,
multiplying fixed offsets by `D!` supplies every needed divisor at once. -/
theorem factorial_common_divisor (D denominator : ℕ) (hPos : 0 < denominator)
    (hBound : denominator ≤ D) : (denominator : ℤ) ∣ (D.factorial : ℤ) := by
  exact_mod_cast Nat.dvd_factorial hPos hBound

theorem exists_closing_without_hub_use (g : Fin 3 → ClosingGroup) (ordinary : List ℤ)
    (negative : Fin 3 → List ℤ) (S : Finset ℤ) (D : ℕ)
    (hOrdinary : (labels Int.add 0 ordinary ++ [output Int.add 0 ordinary]).Nodup)
    (hNegative : ∀ i, (negative i).Nodup)
    (hDenominator : ∀ i, (g i).terminal.coeff.2 ≤ D)
    (hOffsets : ∀ i r, r ∈ (g i).seeds → (D.factorial : ℤ) ∣ r.offset)
    (hShift : ∀ d ∈ ordinary, (D.factorial : ℤ) ∣ d) :
    ∃ Q : IntegralClosing g ordinary negative S 0 1,
      Q.deficit = 0 ∧ Q.interval.arrows = [] := by
  have hDiv (i : Fin 3) : B g i ∣ (D.factorial : ℤ) :=
    factorial_common_divisor D _ (g i).B_pos (hDenominator i)
  have hR := (hDiv 0).trans (integer_output_dvd (dvd_zero _) hShift)
  have hc (i : Fin 3) : B g i ∣ C g i := (hDiv i).trans
    (raw_output_offset_dvd (g i).earlier (dvd_zero _) (hOffsets i))
  obtain ⟨Q,hQ⟩ := exists_integral_closing_without_interval g ordinary negative S
    hOrdinary hNegative hR hc
  have hWidth := Q.interval.width_zero hQ
  have hLen := Q.interval.length_le
  have hEmpty : Q.interval.arrows.length = 0 := by omega
  exact ⟨Q,hQ,List.length_eq_zero_iff.mp hEmpty⟩

end HarmoniousTrees.Compact
