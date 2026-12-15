module

public import HarmoniousTrees.Compact.SignedMenuChoices
public import HarmoniousTrees.Compact.CatalogueTail

@[expose] public section

/-! Uniform probability for the signed menu catalogue. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {n : ℕ} [NeZero n] {C : Type*} [Fintype C]

def signedMenuCatalogue (shifts : Fin 3 → Fin 3 → Finset (ZMod n)) : Finset (SignedMenu n) :=
  univ.filter (fun M => signedMenuCompatible M shifts)

theorem mem_signedMenuCatalogue (shifts : Fin 3 → Fin 3 → Finset (ZMod n)) (M : SignedMenu n) :
    M ∈ signedMenuCatalogue shifts ↔ signedMenuCompatible M shifts := by
  simp [signedMenuCatalogue]

theorem signed_menu_success_has_supply (shifts : Fin 3 → Fin 3 → Finset (ZMod n))
    (B : ℕ) (hShift : ∀ i j, (shifts i j).card ≤ B) (hLarge : 400*B ≤ n)
    (event : SignedMenu n → ZMod n → (ZMod n → C) → Prop) {p : ℝ} (hp : 0 ≤ p)
    (draw : ZMod n → C)
    (hCatalogue : CatalogueSuccess (signedMenuCatalogue shifts) (fun M => signedMenuTrials M shifts) event p draw)
    (M : SignedMenu n) (hCompatible : signedMenuCompatible M shifts) :
    (n : ℝ)*p/4 < (successfulTrials (signedMenuTrials M shifts) (event M) draw).card := by
  have hDomain := signed_menu_trials_card M shifts B hShift hCompatible
  have hNat : n ≤ 2*(signedMenuTrials M shifts).card := by omega
  have hReal : (n : ℝ) ≤ 2*((signedMenuTrials M shifts).card : ℝ) := by exact_mod_cast hNat
  have hSize := hCatalogue M ((mem_signedMenuCatalogue shifts M).mpr hCompatible)
  have hMul := mul_le_mul_of_nonneg_right hReal hp
  linarith

theorem signed_menu_failure_bound (μ : FiniteLaw C) (shifts : Fin 3 → Fin 3 → Finset (ZMod n))
    (B : ℕ) (hShift : ∀ i j, (shifts i j).card ≤ B) (hLarge : 400*B ≤ n)
    (sites : SignedMenu n → ZMod n → Finset (ZMod n))
    (event : SignedMenu n → ZMod n → (ZMod n → C) → Prop)
    (K : ℕ) (hK : 0 < K)
    (hLocal : ∀ M ∈ signedMenuCatalogue shifts, ∀ x ∈ signedMenuTrials M shifts, ∀ u v,
      (∀ s ∈ sites M x, u s = v s) → (event M x u ↔ event M x v))
    (hUse : ∀ M ∈ signedMenuCatalogue shifts, ∀ s,
      ((signedMenuTrials M shifts).filter (fun x => s ∈ sites M x)).card ≤ K)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hProb : ∀ M ∈ signedMenuCatalogue shifts, ∀ x ∈ signedMenuTrials M shifts,
      p ≤ (FiniteLaw.product (fun _ : ZMod n => μ)).probability (event M x)) :
    (FiniteLaw.product (fun _ : ZMod n => μ)).probability
      (fun draw => ¬CatalogueSuccess (signedMenuCatalogue shifts) (fun M => signedMenuTrials M shifts) event p draw)
      ≤ (1+6*(n : ℝ))^10 * (2*Real.exp (-((n : ℝ)*p^2/(64*K^2)))) := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hK₀ : 0 < (K : ℝ) := by exact_mod_cast hK
  have hCount : ((signedMenuCatalogue shifts).card : ℝ) ≤ (1+6*(n : ℝ))^10 := by
    exact_mod_cast (card_le_card (subset_univ (signedMenuCatalogue shifts))).trans_eq
      (by rw [card_univ,card_signedMenu])
  have hSize : 0 < Fintype.card (ZMod n) := by rwa [ZMod.card]
  refine (catalogue_failure_le_sum μ _ _ sites event K hK hLocal hUse hp hp' hProb hSize).trans ?_
  calc
    _ ≤ ∑ _M ∈ signedMenuCatalogue shifts, 2*Real.exp (-((n : ℝ)*p^2/(64*K^2))) := by
      apply sum_le_sum
      intro M hM
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      rw [ZMod.card]
      let m : ℝ := (signedMenuTrials M shifts).card
      have hCard := signed_menu_trials_card M shifts B hShift ((mem_signedMenuCatalogue shifts M).mp hM)
      have hHalf : (n : ℝ)/2 ≤ m := by
        have hNat : n ≤ 2*(signedMenuTrials M shifts).card := by omega
        have hReal : (n : ℝ) ≤ 2*m := by dsimp only [m]; exact_mod_cast hNat
        linarith
      have hTerm := pow_le_pow_left₀ (show 0 ≤ ((n : ℝ)/2)*p by positivity)
        (mul_le_mul_of_nonneg_right hHalf hp) 2
      calc
        (n : ℝ)*p^2/(64*K^2) = (((n : ℝ)/2)*p)^2/(16*(n : ℝ)*K^2) := by field_simp; ring
        _ ≤ (m*p)^2/(16*(n : ℝ)*K^2) := div_le_div_of_nonneg_right hTerm (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hCount (by positivity)

end

end HarmoniousTrees.CompactDense
