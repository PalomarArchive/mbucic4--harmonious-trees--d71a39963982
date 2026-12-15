module

public import HarmoniousTrees.Compact.ExactCostScale
public import HarmoniousTrees.Compact.ReserveScales

@[expose] public section

/-! At the dense exponents a reserved family costs less than the permitted changes. -/

open Finset Filter
open scoped BigOperators Topology symmDiff

namespace HarmoniousTrees.CompactDense

open DenseExact HallPaige

noncomputable section

theorem eventually_scaled_rpow_lt (C : ℝ) {u v : ℝ} (hUV : u < v) :
    ∀ᶠ n : ℕ in atTop, C*(n : ℝ)^u < (n : ℝ)^v := by
  have hN := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hGap : 0 < v-u := sub_pos.mpr hUV
  have hDom : ∀ᶠ n : ℕ in atTop, C < (n : ℝ)^(v-u) :=
    ((tendsto_rpow_atTop hGap).comp hN).eventually (eventually_gt_atTop C)
  filter_upwards [hDom,eventually_ge_atTop (1:ℕ)] with n hDom hn
  have hP : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h := mul_lt_mul_of_pos_right hDom (Real.rpow_pos_of_pos hP u)
  rwa [← Real.rpow_add hP,sub_add_cancel] at h

set_option maxHeartbeats 700000 in
theorem eventually_exact_reserve_budget {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/10000) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n], ∀ (A raw R : Triple (ZMod n)),
      (∀ i, (R i).card = denseExactReserveSize n b) →
      (∀ i, ((raw i ∆ A i).card : ℝ) ≤ (n : ℝ)^(1-50*b)) →
      let digits := ⌈(n : ℝ)^b⌉₊
      let budget := ⌊(n : ℝ)^(1-25*b)⌋₊
      n < 2^digits ∧ 8*reserveBlockSizeBound digits < n ∧
      ((10*budget+2*((6*reserveBlockSizeBound digits)^2*D) : ℕ) : ℝ) < (n : ℝ)^(1-15*b) ∧
      ∀ L : ReserveRelationLibrary R,
        tripleSize (reserveInitialForbidden A raw R)+reserveLibraryCost L digits ≤ budget := by
  have hDom1 := eventually_scaled_rpow_lt 1100 (show b<1 by linarith)
  have hDom2 := eventually_scaled_rpow_lt (10+2000000*(D : ℝ)) (show 1-25*b < 1-15*b by linarith)
  have hDom3 := eventually_scaled_rpow_lt (4*10^14+6) (show 1-33*b < 1-25*b by linarith)
  filter_upwards [eventually_binary_capacity hb,hDom1,hDom2,hDom3,eventually_ge_atTop (1:ℕ)] with
    n hPow hSize hMenu hDom hn
  intro inst A raw R hR hClose digits budget
  let N : ℝ := n
  let Y := N^b
  have hN : 1 ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hN₀ : 0 < N := by linarith
  have hY : 1 ≤ Y := Real.one_le_rpow hN hb.le
  have hQ : (digits : ℝ) ≤ 2*Y := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ Y by positivity)
    change (digits : ℝ) < Y+1 at h
    linarith
  have hQ₁ : 1 ≤ digits := by
    have h := hY.trans (Nat.le_ceil Y)
    exact_mod_cast h
  have hK : (reserveBlockSizeBound digits : ℝ) ≤ 83*Y := by
    unfold reserveBlockSizeBound
    push_cast
    linarith
  have hBudget : (budget : ℝ) ≤ N^(1-25*b) := Nat.floor_le (by positivity)
  have hKF : (8*reserveBlockSizeBound digits : ℝ) < N := by
    calc
      _ ≤ 1100*Y := by linarith
      _ < _ := by simpa [Y,N,Real.rpow_one] using hSize
  change (8*reserveBlockSizeBound digits : ℝ) < (n : ℝ) at hKF
  refine ⟨(show n ≤ 6*n by omega).trans_lt hPow,by exact_mod_cast hKF,?_,?_⟩
  · have hSq := pow_le_pow_left₀ (show 0 ≤ 6*(reserveBlockSizeBound digits : ℝ) by positivity)
      (show 6*(reserveBlockSizeBound digits : ℝ) ≤ 498*Y by linarith) 2
    have hScale : Y^2 ≤ N^(1-25*b) := by
      dsimp only [Y]
      rw [← Real.rpow_natCast (N^b) (2:ℕ),← Real.rpow_mul hN₀.le]
      exact Real.rpow_le_rpow_of_exponent_le hN (by push_cast; linarith)
    have hS : (6*(reserveBlockSizeBound digits : ℝ))^2 ≤ 10^6*N^(1-25*b) := by
      refine hSq.trans ?_
      rw [mul_pow]
      exact mul_le_mul (by norm_num) hScale (by positivity) (by positivity)
    push_cast
    have hMul := mul_le_mul_of_nonneg_right hS (show 0 ≤ (D : ℝ) by positivity)
    calc
      _ ≤ 10*N^(1-25*b)+2*((10^6*N^(1-25*b))*(D : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hBudget (by norm_num))
          (mul_le_mul_of_nonneg_left hMul (by norm_num))
      _ = (10+2000000*(D : ℝ))*N^(1-25*b) := by ring
      _ < _ := hMenu
  · intro L
    have hRSize : (taggedVertices R).card = 3*denseExactReserveSize n b := by
      rw [card_taggedVertices,tripleSize,Fin.sum_univ_three,hR,hR,hR]
      omega
    have hRCard : ((taggedVertices R).card : ℝ) ≤ 3*N^(1-40*b) := by
      rw [hRSize,Nat.cast_mul,Nat.cast_ofNat,denseExactReserveSize]
      exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
    have hCyclic : 2^L.d ≤ 6*n := by
      have h := L.bounded_size
      rw [ReserveMarking.card_cube] at h
      have hCard (i : Fin 3) : (R i).card ≤ n := by
        simpa only [card_univ,ZMod.card] using card_le_card (subset_univ (R i))
      rw [card_taggedVertices,tripleSize,Fin.sum_univ_three] at h
      linarith [hCard 0,hCard 1,hCard 2]
    have hDepth : L.d ≤ digits := by
      by_contra! h
      have hPow' : 6*n < 2^digits := hPow
      exact hCyclic.not_gt (hPow'.trans (Nat.pow_lt_pow_right (by decide : 1 < 2) h))
    have hCost : (reserveLibraryCost L digits : ℝ) ≤ 4*10^14*N^(1-33*b) := by
      have hCost' := reserve_library_cost_polynomial L digits digits hQ₁ le_rfl hDepth
      have hCast : (reserveLibraryCost L digits : ℝ) ≤ 10^12*((taggedVertices R).card : ℝ)*(digits : ℝ)^7 := by
        exact_mod_cast hCost'
      calc
        _ ≤ 10^12*(3*N^(1-40*b))*(2*Y)^7 := hCast.trans
          (mul_le_mul (mul_le_mul_of_nonneg_left hRCard (by positivity))
            (pow_le_pow_left₀ (by positivity) hQ 7) (by positivity) (by positivity))
        _ = (3*2^7*10^12)*N^(1-33*b) := by
          dsimp only [Y]
          rw [mul_pow,← Real.rpow_natCast (N^b) (7:ℕ),← Real.rpow_mul hN₀.le]
          have hProd : N^(1-40*b)*N^(b*(7:ℝ)) = N^(1-33*b) := by
            rw [← Real.rpow_add hN₀]; congr 1; ring
          norm_num at hProd ⊢
          calc
            _ = (3*2^7*10^12)*(N^(1-40*b)*N^(b*7)) := by ring
            _ = _ := by rw [hProd]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hSetup : (tripleSize (reserveInitialForbidden A raw R) : ℝ) ≤ 6*N^(1-33*b) := by
      have hThin (i : Fin 3) : ((R i).card : ℝ) ≤ N^(1-33*b) := by
        rw [hR i,denseExactReserveSize]
        exact (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith))
      have hSdiff (i : Fin 3) : (((raw i \ A i).card : ℕ) : ℝ) ≤ N^(1-33*b) := by
        have hSub : ((raw i \ A i).card : ℝ) ≤ (raw i ∆ A i).card :=
          by exact_mod_cast card_le_card (symmDiff_subset_sdiff (s := raw i) (t := A i))
        exact hSub.trans ((hClose i).trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith)))
      rw [tripleSize,Fin.sum_univ_three]
      push_cast
      have hi (i : Fin 3) : ((reserveInitialForbidden A raw R i).card : ℝ) ≤ 2*N^(1-33*b) := by
        have hUnion : ((reserveInitialForbidden A raw R i).card : ℝ) ≤ (R i).card+(raw i \ A i).card :=
          by exact_mod_cast card_union_le (R i) (raw i \ A i)
        linarith [hThin i,hSdiff i]
      linarith [hi 0,hi 1,hi 2]
    apply Nat.le_floor
    push_cast
    linarith

end

end HarmoniousTrees.CompactDense
