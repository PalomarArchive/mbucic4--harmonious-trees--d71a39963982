module

public import HarmoniousTrees.Compact.TripleLayer
public import HarmoniousTrees.Compact.ClosingLinear

@[expose] public section

/-! Iterating the common layer bound a fixed number of times still
gives a bound linear in the number of off-hub vertices. -/

namespace HarmoniousTrees.Compact

def layerHeight (n K M : ℕ) (A B c initial : ℤ) : ℕ → ℤ
  | 0 => initial
  | j+1 => layerCost n K M A B c (layerHeight n K M A B c initial j)

theorem layerHeight_nonneg {n K M : ℕ} {A B c initial : ℤ} (hc : 0 ≤ c) (h0 : 0 ≤ initial)
    (j : ℕ) : 0 ≤ layerHeight n K M A B c initial j := by
  induction j with
  | zero => exact h0
  | succ j ih => exact le_max_of_le_left (mul_nonneg hc ih)

theorem layerHeight_linear (K M D C : ℕ) (A B c : ℤ) (hc : 0 ≤ c) (j : ℕ) :
    ∃ E : ℕ, ∀ (h n : ℕ) (initial : ℤ), 0 < h → n ≤ D*h →
      0 ≤ initial → initial ≤ (C:ℤ)*h →
      layerHeight n K M A B c initial j ≤ (E:ℤ)*h := by
  induction j with
  | zero => exact ⟨C,fun _ _ _ _ _ _ h => h⟩
  | succ j ih =>
    obtain ⟨F,hF⟩ := ih
    obtain ⟨L,hL,hCap⟩ := closingLayerCap_linear (tripleSites K M A B)
    let T : ℤ := c*F
    let U : ℤ := L*((D:ℤ)+((K:ℤ)+1)*T+1)
    refine ⟨(max T U).toNat,?_⟩
    intro h n initial hh hn h0 hi
    let H := layerHeight n K M A B c initial j
    have hH : 0 ≤ H := layerHeight_nonneg hc h0 j
    have hF' : c*H ≤ T*h := by
      dsimp only [T]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hF h n initial hh hn h0 hi) hc
    have hTriple : tripleHeight K (c*H) ≤ ((K:ℤ)+1)*T*h := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hF' (by positivity)
    have hTotal : (n:ℤ)+tripleHeight K (c*H)+1 ≤ ((D:ℤ)+((K:ℤ)+1)*T+1)*h := by
      have hN : (n:ℤ) ≤ (D:ℤ)*h := by exact_mod_cast hn
      rw [add_mul,add_mul,one_mul]
      exact add_le_add (add_le_add hN hTriple) (by omega)
    have hT : 0 ≤ tripleHeight K (c*H) := by unfold tripleHeight; positivity
    have hU : closingLayerCap n (tripleSites K M A B) (tripleHeight K (c*H)) ≤ U*h := by
      dsimp only [U]
      rw [mul_assoc]
      exact (hCap n _ hT).trans (mul_le_mul_of_nonneg_left hTotal hL)
    rw [layerHeight,layerCost]
    exact max_le
      (hF'.trans (mul_le_mul_of_nonneg_right ((le_max_left T U).trans (by omega)) (by positivity)))
      (hU.trans (mul_le_mul_of_nonneg_right ((le_max_right T U).trans (by omega)) (by positivity)))

end HarmoniousTrees.Compact
