module

public import HarmoniousTrees.Compact.HeldSide
public import HarmoniousTrees.Compact.BareHeld
public import HarmoniousTrees.Compact.HeldBranchClosing

@[expose] public section

/-! Common scaling of the two endpoint constructions. -/

namespace HarmoniousTrees.Compact

open TwoRootedChains

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

def windowWidth (K : ℕ) := 6 + (3*K + 2^(3*K)*(2*K+2))

theorem PathPlace.reusable_bare (P : PathPlace parent) (base : PartialRows parent root)
    (hp : P.atPos 1 ∈ base.used) (hq : P.atPos 24 ∈ base.used)
    (hp₀ : base.value (P.atPos 1) ≠ 0) (hq₀ : base.value (P.atPos 24) ≠ 0) (K : ℕ) :
    ReusableClosing base P.bareInternal.toFinset {P.atPos 24} (windowWidth K) := by
  intro d hd H hH _
  let Q := P.prepareBare (base.scaleRows d hd) (by simpa using hp) (by simpa using hq)
    (by rw [base.scaleRows_value hd hp]; exact mul_ne_zero hd hp₀)
    (by rw [base.scaleRows_value hd hq]; exact mul_ne_zero hd hq₀)
  refine ⟨Q,rfl,rfl,?_⟩
  have h : Q.Small (2+2^2*1) d H := by
    apply Q.small_of_seeds 2 1 le_rfl d H hH
    · exact le_rfl
    · change ∀ r ∈ [bareSeed], rowBound 1 ((1:ℤ)*H) r
      simp [rowBound,bareSeed,hH]
    · change ∀ o ∈ ([] : List ℤ), |o| ≤ (1:ℤ)*H
      simp
    · change ∀ r ∈ [bareSeed], d ∣ r.offset
      simp [bareSeed]
  exact h.mono hH (Nat.le_add_right 6 _)

namespace SidePaths

theorem r_scale (d a b : ℤ) (i : Fin 3) : r (d*a) (d*b) i = d * r a b i := by
  fin_cases i <;> simp [r] <;> ring

theorem p_scale (d a b : ℤ) (i : Fin 3) : p (d*a) (d*b) i = d*p a b i := by
  simp only [p,r_scale]
  ring

theorem q_scale (c : ℕ) (d a b : ℤ) (i : Fin 3) : q c (d*a) (d*b) i = d*q c a b i := by
  simp only [q,r_scale]
  ring

theorem u_scale (d a b : ℤ) (i : Fin 3) : u (d*a) (d*b) 0 i = d*u a b 0 i := by
  fin_cases i <;> simp [u,p_scale] <;> ring

theorem y_scale (c : ℕ) (d a b : ℤ) (i : Fin 3) (j : ℕ) :
    y c (d*a) (d*b) 0 i j = d*y c a b 0 i j := by
  simp only [y,q_scale,u_scale]
  ring

theorem u_abs (a b H : ℤ) (hH : 0 ≤ H) (hp : ∀ i, |p a b i| ≤ H) (i : Fin 3) :
    |u a b 0 i| ≤ 2*H := by
  fin_cases i
  · simpa [u] using (show 0 ≤ 2*H by omega)
  · simpa [u] using (hp 0).trans (show H ≤ 2*H by omega)
  · simpa [u,two_mul] using (abs_add_le (p a b 0) (p a b 1)).trans (add_le_add (hp 0) (hp 1))

theorem seed_bound {a b d H : ℤ} {c K : ℕ} (hH : 0 ≤ H) (hc : c ≤ K)
    (hp : ∀ i, |p (d*a) (d*b) i| ≤ H) (hq : ∀ i, |q c (d*a) (d*b) i| ≤ H)
    {r : RawRow} (hr : r ∈ Place.seedRows c (d*a) (d*b)) :
    rowBound (2*K+2) (((2*K+2 : ℕ):ℤ)*H) r ∧ d ∣ r.offset := by
  obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp hr
  have hj : j.val+1 ≤ K := j.isLt.trans_le hc
  refine ⟨⟨Nat.zero_le _,show j.val+1 ≤ 2*K+2 by omega,?_⟩,?_⟩
  · change |y c (d*a) (d*b) 0 i (j.val+1)| ≤ _
    unfold y
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    refine (add_le_add (hq i) (mul_le_mul (show ((j.val+1:ℕ):ℤ) ≤ K by exact_mod_cast hj)
      (u_abs _ _ _ hH hp i) (abs_nonneg _) (Int.natCast_nonneg _))).trans ?_
    push_cast
    linarith
  · change d ∣ y c (d*a) (d*b) 0 i (j.val+1)
    rw [y_scale]
    exact dvd_mul_right _ _

end SidePaths
end HarmoniousTrees.Compact
