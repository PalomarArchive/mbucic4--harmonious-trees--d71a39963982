module

public import HarmoniousTrees.Compact.ClosingGroups

@[expose] public section

/-! Residue classes that keep all three closing parameters integral. -/

namespace HarmoniousTrees.Compact

open RootedChains TwoRootedChains

structure ClosingResidues (A B C : Fin 3 → ℤ) (R : ℤ) where
  base : Fin 3 → ℤ
  step : ℤ
  deficit : ℤ
  step_pos : 0 < step
  deficit_nonneg : 0 ≤ deficit
  deficit_lt : deficit < B 0
  integer_parameters : ∀ a : Fin 3 → ℤ,
    let w := base 0 + step*a 0
    let s := base 1 + step*a 1
    let t := base 2 + step*a 2
    (B 0 ∣ s-deficit-A 0*(w+R)-C 0) ∧
    (B 1 ∣ t-A 1*s-C 1) ∧
    (B 2 ∣ w-A 2*t-C 2)

theorem closing_residues_with_bounds (A B C : Fin 3 → ℤ) (R : ℤ) (hB : ∀ i, 0 < B i) :
    ∃ res : ClosingResidues A B C R,
      res.step = B 0 * B 1 * B 2 ∧
      ∀ i, |res.base i| ≤ |A 2*C 1|+|C 2|+|C 1| := by
  let b := A 2 * C 1 + C 2
  let D := B 0 * B 1 * B 2
  let n := -A 0*(b+R)-C 0
  let d := n % B 0
  have hD (i : Fin 3) : B i ∣ D := by
    fin_cases i
    · exact ⟨B 1 * B 2, by dsimp [D]; ring⟩
    · exact ⟨B 0 * B 2, by dsimp [D]; ring⟩
    · exact ⟨B 0 * B 1, by dsimp [D]; ring⟩
  have dNonneg : 0 ≤ d := Int.emod_nonneg _ (hB 0).ne'
  have dSmall : d < B 0 := Int.emod_lt_of_pos _ (hB 0)
  refine ⟨⟨![b,0,C 1],D,d,mul_pos (mul_pos (hB 0) (hB 1)) (hB 2),dNonneg,dSmall,?_⟩,
    rfl,?_⟩
  · intro a
    change (B 0 ∣ 0+D*a 1-d-A 0*(b+D*a 0+R)-C 0) ∧
      (B 1 ∣ C 1+D*a 2-A 1*(0+D*a 1)-C 1) ∧
      (B 2 ∣ b+D*a 0-A 2*(C 1+D*a 2)-C 2)
    have h0 : B 0 ∣ n-d := by
      refine ⟨n / B 0,?_⟩
      have h := Int.emod_add_mul_ediv n (B 0)
      change d + B 0*(n / B 0) = n at h
      omega
    refine ⟨?_,?_,?_⟩
    · rw [show (0+D*a 1-d-A 0*(b+D*a 0+R)-C 0) =
        (n-d)+D*(a 1-A 0*a 0) by dsimp [n]; ring]
      exact dvd_add h0 (dvd_mul_of_dvd_left (hD 0) _)
    · rw [show C 1+D*a 2-A 1*(0+D*a 1)-C 1 = D*(a 2-A 1*a 1) by ring]
      exact dvd_mul_of_dvd_left (hD 1) _
    · rw [show b+D*a 0-A 2*(C 1+D*a 2)-C 2 = D*(a 0-A 2*a 2) by dsimp [b]; ring]
      exact dvd_mul_of_dvd_left (hD 2) _
  · intro i
    fin_cases i
    · exact (abs_add_le (A 2*C 1) (C 2)).trans (le_add_of_nonneg_right (abs_nonneg _))
    · change |(0:ℤ)| ≤ _
      simp
      positivity
    · change |C 1| ≤ _
      have ha := abs_nonneg (A 2*C 1)
      have hc := abs_nonneg (C 2)
      omega

theorem closing_residues (A B C : Fin 3 → ℤ) (R : ℤ) (hB : ∀ i, 0 < B i) :
    Nonempty (ClosingResidues A B C R) := by
  obtain ⟨res,_,_⟩ := closing_residues_with_bounds A B C R hB
  exact ⟨res⟩

/-- If the fixed offsets have the necessary common divisor, the three
integer chains close directly with no hub shifts. -/
theorem closing_residues_without_interval_bound (A B C : Fin 3 → ℤ) (R : ℤ)
    (hB : ∀ i, 0 < B i) (hR : B 0 ∣ R) (hC : ∀ i, B i ∣ C i) :
    ∃ res : ClosingResidues A B C R,
      res.deficit = 0 ∧ res.base = (fun _ => 0) ∧ res.step = B 0*B 1*B 2 := by
  let D := B 0 * B 1 * B 2
  have hD (i : Fin 3) : B i ∣ D := by
    fin_cases i
    · exact ⟨B 1 * B 2, by dsimp [D]; ring⟩
    · exact ⟨B 0 * B 2, by dsimp [D]; ring⟩
    · exact ⟨B 0 * B 1, by dsimp [D]; ring⟩
  refine ⟨⟨fun _ => 0,D,0,mul_pos (mul_pos (hB 0) (hB 1)) (hB 2),le_rfl,hB 0,?_⟩,
    rfl,rfl,rfl⟩
  intro a
  simp only [zero_add,sub_zero]
  refine ⟨?_,?_,?_⟩
  · rw [show D*a 1-A 0*(D*a 0+R)-C 0 = D*(a 1-A 0*a 0)-(A 0*R+C 0) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left (hD 0) _) (dvd_add (dvd_mul_of_dvd_right hR _) (hC 0))
  · rw [show D*a 2-A 1*(D*a 1)-C 1 = D*(a 2-A 1*a 1)-C 1 by ring]
    exact dvd_sub (dvd_mul_of_dvd_left (hD 1) _) (hC 1)
  · rw [show D*a 0-A 2*(D*a 2)-C 2 = D*(a 0-A 2*a 2)-C 2 by ring]
    exact dvd_sub (dvd_mul_of_dvd_left (hD 2) _) (hC 2)

theorem closing_residues_without_interval (A B C : Fin 3 → ℤ) (R : ℤ)
    (hB : ∀ i, 0 < B i) (hR : B 0 ∣ R) (hC : ∀ i, B i ∣ C i) :
    ∃ res : ClosingResidues A B C R, res.deficit = 0 := by
  obtain ⟨res,h,_,_⟩ := closing_residues_without_interval_bound A B C R hB hR hC
  exact ⟨res,h⟩

def evalRaw (a b : ℤ) (row : RawRow) : ℤ :=
  (row.coeff.1 : ℤ)*a + (row.coeff.2 : ℤ)*b + row.offset

theorem evalRaw_add (a b : ℤ) (u v : RawRow) :
    evalRaw a b (rawAdd u v) = evalRaw a b u + evalRaw a b v := by
  simp only [evalRaw,rawAdd,plus,Nat.cast_add]
  ring

@[simp] theorem evalRaw_start (a b : ℤ) : evalRaw a b rawStart = a := by
  simp [evalRaw,rawStart,start]

theorem raw_terminal_value {t : RawRow} {v z : ℤ}
    (hDiv : (t.coeff.2 : ℤ) ∣ z - t.coeff.1*v - t.offset) :
    evalRaw v ((z-t.coeff.1*v-t.offset) / t.coeff.2) t = z := by
  have h := Int.mul_ediv_cancel' hDiv
  unfold evalRaw
  omega

theorem raw_numerator (t row : RawRow) (v x z : ℤ) (h : evalRaw v x t = z) :
    (t.coeff.2 : ℤ) * evalRaw v x row =
      (solveGroup t row).1*v + (solveGroup t row).2.1*z + (solveGroup t row).2.2 := by
  dsimp [solveGroup,solved,evalRaw] at *
  rw [← h]
  ring

theorem ClosingGroup.chain_closes (g : ClosingGroup) {v z : ℤ}
    (hv : (g.terminal.coeff.2 : ℤ) ∣ z - g.terminal.coeff.1*v - g.terminal.offset) :
    let x := (z-g.terminal.coeff.1*v-g.terminal.offset) / g.terminal.coeff.2
    output Int.add v (g.shifts.map (evalRaw v x)) = z := by
  dsimp only
  let x := (z-g.terminal.coeff.1*v-g.terminal.offset) / g.terminal.coeff.2
  have h := map_chain_output rawAdd Int.add (evalRaw v x) (evalRaw_add v x) rawStart g.shifts
  rw [evalRaw_start] at h
  exact h.trans (raw_terminal_value hv)

end HarmoniousTrees.Compact
