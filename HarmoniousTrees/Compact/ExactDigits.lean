module

public import HarmoniousTrees.DistributedTrades

@[expose] public section

/-! Bounded local binary relations for a balanced subset of a reserve. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

open DigitTrades DistributedTrades CubeTransfers

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n b : ℕ} [NeZero n]

private theorem binary_digit_bound (x j : ℕ) : |(digit 2 x j : ℤ)| ≤ 1 := by
  rw [abs_of_nonneg (Int.natCast_nonneg _)]
  have h : digit 2 x j < 2 := Nat.mod_lt _ (by omega)
  exact_mod_cast (show digit 2 x j ≤ 1 by omega)

def localBinaryResidual (a : V → ZMod n) (r f : V → ℤ) (t : ℕ → V → ℤ) (j : ℕ) (x : V) : ℤ :=
  -(r x * (digit 2 (a x).val j : ℤ)) + f x * (digit 2 n j : ℤ) + 2*t (j+1) x-t j x

/-- One input relation per selected vertex is enough. Modulus and carry relations
are spread over all vertices with uniformly bounded coefficients. -/
theorem binary_relation_residuals (hb : n < 2^b) (a : V → ZMod n) (r : V → ℤ)
    (hR : ∀ v, |r v| ≤ 1) (hZero : ∑ v, (r v : ZMod n)*a v = 0) :
    ∃ (f : V → ℤ) (t : ℕ → V → ℤ),
      (∀ x, |f x| ≤ 1) ∧ (∀ j x, |t j x| ≤ 2) ∧
      (∀ x, t 0 x = 0 ∧ t b x = 0) ∧
      ∀ j < b, (∀ x, |localBinaryResidual a r f t j x| ≤ 8) ∧
        (∑ x, localBinaryResidual a r f t j x) = 0 := by
  let H : ℤ := Fintype.card V
  let total : ℤ := ∑ x, r x*((a x).val : ℤ)
  have hTotal : (total : ZMod n) = 0 := by
    simpa only [total, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] using hZero
  obtain ⟨u,hU⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd total n).mp hTotal
  have hUbound : |u| ≤ H := by
    have hAbs : |total| ≤ H*n := by
      calc
        _ ≤ ∑ x, |r x*((a x).val : ℤ)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x : V, (n : ℤ) := by
          apply sum_le_sum
          intro x _
          have hv : ((a x).val : ℤ) ≤ n := by exact_mod_cast (a x).val_lt.le
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
          simpa only [one_mul] using mul_le_mul (hR x) hv (Int.natCast_nonneg _) (by norm_num)
        _ = _ := by simp [H,nsmul_eq_mul]
    rw [hU,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)] at hAbs
    exact le_of_mul_le_mul_left (by simpa only [mul_comm] using hAbs)
      (by exact_mod_cast NeZero.pos n : (0 : ℤ) < n)
  let W (j : ℕ) := (∑ x, r x*(digit 2 (a x).val j : ℤ)) - u*(digit 2 n j : ℤ)
  have hW (j : ℕ) : |W j| ≤ 2*H := by
    have hA (x : V) : |r x * (digit 2 (a x).val j : ℤ)| ≤ 1 := by
      rw [abs_mul]
      simpa only [one_mul] using
        mul_le_mul (hR x) (binary_digit_bound (a x).val j) (abs_nonneg _) (by norm_num)
    have hS : |∑ x, r x*(digit 2 (a x).val j : ℤ)| ≤ H :=
      (abs_sum_le_sum_abs _ _).trans (by simpa [H] using sum_le_sum (fun x (_ : x ∈ univ) => hA x))
    have hu : |u*(digit 2 n j : ℤ)| ≤ H := by
      rw [abs_mul]
      simpa only [mul_one] using
        mul_le_mul hUbound (binary_digit_bound n j) (abs_nonneg _) (by positivity : 0 ≤ H)
    dsimp only [W]
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
  have hWZero : (∑ j ∈ range b, W j*(2 : ℤ)^j) = 0 := by
    have hDigit {x : ℕ} (hx : x < 2^b) :
        (∑ j ∈ range b, (digit 2 x j : ℤ)*(2 : ℤ)^j) = (x : ℤ) := by
      simpa only [Nat.cast_ofNat] using (digitSum hx)
    simp only [W, sub_mul, sum_sub_distrib, sum_mul, mul_assoc, ← mul_sum]
    rw [hDigit hb, sum_comm]
    have hReorder (x : V) : r x*(∑ j ∈ range b, (digit 2 (a x).val j : ℤ)*2^j) =
        r x*((a x).val : ℤ) := by
      rw [hDigit (lt_trans (a x).val_lt hb)]
    simp_rw [← mul_sum,hReorder]
    change total - u*n = 0
    rw [hU]
    ring
  obtain ⟨T,hT₀,hTb,hStep,hT⟩ := boundedSignedCarry (show (2 : ℤ) ≤ 2 by norm_num) b
    (H := 2*H) (by positivity) W (fun j _ => by simpa using hW j) hWZero
  obtain ⟨f,hF,hFsum⟩ := signed_bounded_sum_exists (univ : Finset V)
    (A := 1) (target := u) (by norm_num) (by simpa [H] using hUbound)
  have hDistrib (j : ℕ) (hj : j ≤ b) :=
    signed_bounded_sum_exists (univ : Finset V) (A := 2) (target := T j) (by norm_num)
      (by simpa [H,mul_comm] using hT j hj)
  choose carry hCarry hCarrySum using hDistrib
  let t (j : ℕ) : V → ℤ := if hj : 0 < j ∧ j < b then carry j (by omega) else 0
  have hTsum (j : ℕ) (hj : j ≤ b) : (∑ x, t j x) = T j := by
    by_cases h : 0 < j ∧ j < b
    · simpa only [t,dite_eq_left h] using hCarrySum j hj
    · have hEnd : j=0 ∨ j=b := by omega
      rcases hEnd with rfl | rfl
      · simp [t,hT₀]
      · simp [t,hTb]
  have hBound (j : ℕ) (x : V) : |t j x| ≤ 2 := by
    by_cases h : 0 < j ∧ j < b
    · simpa only [t,dite_eq_left h] using hCarry j (by omega) x (mem_univ x)
    · simp [t,h]
  refine ⟨f,t,fun x => hF x (mem_univ _),hBound,fun x => by simp [t],?_⟩
  intro j hj
  constructor
  · intro x
    have hA : |r x*(digit 2 (a x).val j : ℤ)| ≤ 1 := by
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (hR x) (binary_digit_bound (a x).val j)
        (abs_nonneg _) (by norm_num)
    have hB : |f x*(digit 2 n j : ℤ)| ≤ 1 := by
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (hF x (mem_univ _)) (binary_digit_bound n j)
        (abs_nonneg _) (by norm_num)
    have hC := abs_le.mp (hBound (j+1) x)
    have hD := abs_le.mp (hBound j x)
    have hA' := abs_le.mp hA
    have hB' := abs_le.mp hB
    apply abs_le.mpr
    unfold localBinaryResidual
    omega
  · simp only [localBinaryResidual, sum_sub_distrib, sum_add_distrib, sum_neg_distrib,
      ← sum_mul, ← mul_sum, hFsum, hTsum j hj.le, hTsum (j+1) hj]
    have hEq := hStep j hj
    dsimp only [W] at hEq
    linarith

variable {K : Type*} [Fintype K] {dim : ℕ}

def localRelationSum (a : Cube dim → ZMod n) (w : Cube dim → K → ℤ)
    (r f : Cube dim → ℤ) (t : ℕ → Cube dim → ℤ)
    (input : Cube dim → ℤ) (digits : ℕ → Cube dim → ℤ) (coordinates : K → Cube dim → ℤ)
    (x : Cube dim) : ℤ :=
  r x * (input x - (∑ j ∈ range b, (digit 2 (a x).val j : ℤ)*digits j x) -
    (∑ k, w x k*coordinates k x)) +
  f x * (∑ j ∈ range b, (digit 2 n j : ℤ)*digits j x) +
  ∑ j ∈ range b, t (j+1) x * (2*digits j x-digits (j+1) x)

private theorem localRelationSum_expand (a : Cube dim → ZMod n) (w : Cube dim → K → ℤ)
    (r f : Cube dim → ℤ) (t : ℕ → Cube dim → ℤ)
    (input : Cube dim → ℤ) (digits : ℕ → Cube dim → ℤ) (coordinates : K → Cube dim → ℤ)
    (x : Cube dim) (h₀ : t 0 x = 0) (hb : t b x = 0) :
    localRelationSum (b := b) a w r f t input digits coordinates x =
      r x * input x + ∑ k, -(r x*w x k)*coordinates k x +
        ∑ j ∈ range b, localBinaryResidual a r f t j x*digits j x := by
  have hCarry := carryWeight 2 b (fun j => t j x) (fun j => digits j x)
  simp only [h₀,hb,zero_mul,add_zero,sub_zero] at hCarry
  unfold localRelationSum
  rw [← hCarry]
  simp only [localBinaryResidual, sub_mul, add_mul, neg_mul, sum_sub_distrib,
    sum_add_distrib, sum_neg_distrib, mul_assoc, ← mul_sum]
  ring

/-- Bounded selections of input, modulus, carry and exchange relations realise
the prescribed balanced signed selection of the input charges formally.
Taking the input coefficients in `{0,1}` specialises this to subsets. -/
theorem compact_exact_relation_selection (hb : n < 2^b)
    (a : Cube dim → ZMod n) (w : Cube dim → K → ℤ)
    (r : Cube dim → ℤ) (hr : ∀ x, |r x| ≤ 1) (hw : ∀ x k, |w x k| ≤ 1)
    (hCyclic : ∑ x, (r x : ZMod n)*a x = 0) (hInt : ∀ k, ∑ x, r x*w x k = 0) :
    ∃ (f : Cube dim → ℤ) (t : ℕ → Cube dim → ℤ)
      (digitEx : ℕ → Cube dim → Cube dim → ℤ) (coordEx : K → Cube dim → Cube dim → ℤ),
      (∀ x, |f x| ≤ 1) ∧ (∀ j x, |t j x| ≤ 2) ∧ (∀ x, t b x = 0) ∧
      (∀ j < b, ExchangeBounds 8 (digitEx j)) ∧ (∀ k, ExchangeBounds 1 (coordEx k)) ∧
      ∀ (input : Cube dim → ℤ) (digits : ℕ → Cube dim → ℤ) (coords : K → Cube dim → ℤ),
        (∑ x, localRelationSum (b := b) a w r f t input digits coords x) =
        (∑ x, r x*input x) +
          (∑ k, ∑ x, ∑ y, coordEx k x y * (coords k x-coords k y)) +
          ∑ j ∈ range b, ∑ x, ∑ y, digitEx j x y * (digits j x-digits j y) := by
  classical
  obtain ⟨f,t,hF,hT,hEnds,hRes⟩ := binary_relation_residuals hb a r hr hCyclic
  have hDigits (j : ℕ) (hj : j < b) :=
    cube_exchange dim (localBinaryResidual a r f t j) (by norm_num : (0 : ℤ) ≤ 8) (hRes j hj).1 (hRes j hj).2
  have hCoords (k : K) := cube_exchange dim (fun x => -(r x*w x k)) (by norm_num : (0 : ℤ) ≤ 1)
    (fun x => by
      rw [abs_neg,abs_mul]
      simpa only [one_mul] using mul_le_mul (hr x) (hw x k) (abs_nonneg _) (by norm_num))
    (by simp only [sum_neg_distrib,hInt,neg_zero])
  choose d hD₁ hD₂ hD₃ hDsum using hDigits
  choose c hC₁ hC₂ hC₃ hCsum using hCoords
  let d' (j : ℕ) := if hj : j < b then d j hj else 0
  refine ⟨f,t,d',c,hF,hT,fun x => (hEnds x).2,
    fun j hj => by simpa only [d',dite_eq_left hj] using
      (show ExchangeBounds 8 (d j hj) from ⟨hD₁ j hj,hD₂ j hj,hD₃ j hj⟩),
    fun k => ⟨hC₁ k,hC₂ k,hC₃ k⟩,?_⟩
  intro input digits coords
  have hD : (∑ x : Cube dim, ∑ j ∈ range b, localBinaryResidual a r f t j x*digits j x) =
      ∑ j ∈ range b, ∑ x, ∑ y, d' j x y*(digits j x-digits j y) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    simpa only [d',dite_eq_left hj'] using (hDsum j hj' (digits j)).symm
  have hC : (∑ x : Cube dim, ∑ k, -(r x*w x k)*coords k x) =
      ∑ k, ∑ x, ∑ y, c k x y*(coords k x-coords k y) := by
    rw [sum_comm]
    exact sum_congr rfl (fun k _ => (hCsum k (coords k)).symm)
  simp_rw [fun x => localRelationSum_expand a w r f t input digits coords x (hEnds x).1 (hEnds x).2]
  simp only [sum_add_distrib,hD,hC]

end

end HarmoniousTrees.CompactDense
