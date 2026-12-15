module

public import HarmoniousTrees.Compact.ClosingResidues

@[expose] public section

/-! A bounded closing forest contributes bounded coefficients and offsets
linear in the largest fixed offset. -/

namespace HarmoniousTrees.Compact

open RootedChains TwoRootedChains

def rowBound (C : ℕ) (H : ℤ) (r : RawRow) : Prop :=
  r.coeff.1 ≤ C ∧ r.coeff.2 ≤ C ∧ |r.offset| ≤ H

theorem rowBound_add {C : ℕ} {H : ℤ} {u v : RawRow}
    (hu : rowBound C H u) (hv : rowBound C H v) : rowBound (2*C) (2*H) (rawAdd u v) := by
  obtain ⟨h₁,h₂,h₃⟩ := hu
  obtain ⟨h₄,h₅,h₆⟩ := hv
  simp only [rowBound,rawAdd,plus]
  exact ⟨by omega,by omega,(abs_add_le _ _).trans (by omega)⟩

theorem rowBound_mono {C D : ℕ} {H K : ℤ} {r : RawRow}
    (hC : C ≤ D) (hH : H ≤ K) (h : rowBound C H r) : rowBound D K r :=
  ⟨h.1.trans hC,h.2.1.trans hC,h.2.2.trans hH⟩

theorem raw_output_bound {assigned shifts : List RawRow} {input : RawRow}
    {C : ℕ} {H : ℤ} (hEarlier : RawEarlier assigned input shifts)
    (hInput : rowBound C H input) (hAssigned : ∀ r ∈ assigned, rowBound C H r) :
    rowBound (2^shifts.length*C) (2^shifts.length*H) (output rawAdd input shifts) := by
  have hH : 0 ≤ H := (abs_nonneg input.offset).trans hInput.2.2
  induction shifts generalizing C H assigned input with
  | nil => simpa [output] using hInput
  | cons q rest ih =>
    have hNext := rowBound_add hInput (hAssigned q hEarlier.1)
    have hHave : ∀ r ∈ input::assigned, rowBound (2*C) (2*H) r := by
      intro r hr
      apply rowBound_mono (by omega : C ≤ 2*C) (by omega : H ≤ 2*H)
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hInput
      · exact hAssigned r hr
    have h := ih hEarlier.2 hNext hHave (by omega)
    simpa only [List.length_cons,pow_succ,mul_assoc,output] using h

theorem raw_labels_bound {assigned shifts : List RawRow} {input r : RawRow}
    {C : ℕ} {H : ℤ} (hEarlier : RawEarlier assigned input shifts)
    (hInput : rowBound C H input) (hAssigned : ∀ r ∈ assigned, rowBound C H r)
    (hRow : r ∈ labels rawAdd input shifts) :
    rowBound (2^shifts.length*C) (2^shifts.length*H) r := by
  have hH : 0 ≤ H := (abs_nonneg input.offset).trans hInput.2.2
  induction shifts generalizing C H assigned input with
  | nil => simp [labels] at hRow
  | cons q rest ih =>
    rcases List.mem_cons.mp hRow with rfl | hTail
    · apply rowBound_mono _ _ hInput
      · simpa only [one_mul] using Nat.mul_le_mul_right C
          (Nat.one_le_pow _ 2 (by decide) : 1 ≤ 2^(q::rest).length)
      · exact le_mul_of_one_le_left hH (one_le_pow₀ (by norm_num : (1:ℤ) ≤ 2))
    · have hNext := rowBound_add hInput (hAssigned q hEarlier.1)
      have hHave : ∀ r ∈ input::assigned, rowBound (2*C) (2*H) r := by
        intro r hr
        apply rowBound_mono (by omega : C ≤ 2*C) (by omega : H ≤ 2*H)
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hInput
        · exact hAssigned r hr
      have h := ih hEarlier.2 hNext hHave hTail (by omega)
      simpa only [List.length_cons,pow_succ,mul_assoc] using h

theorem ClosingGroup.terminal_bound (g : ClosingGroup) {C : ℕ} {H : ℤ}
    (hC : 1 ≤ C) (hH : 0 ≤ H) (hSeeds : ∀ r ∈ g.seeds, rowBound C H r) :
    rowBound (2^g.shifts.length*C) (2^g.shifts.length*H) g.terminal :=
  raw_output_bound g.earlier (by simpa [rowBound,rawStart,start] using And.intro hC hH) hSeeds

end HarmoniousTrees.Compact
