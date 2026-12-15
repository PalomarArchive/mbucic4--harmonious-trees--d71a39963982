module

public import HarmoniousTrees.Compact.ProductTail
public import HarmoniousTrees.Compact.ExactRandomStats

@[expose] public section

/-! Count and Fourier concentration for local events with varying independent one-site laws. -/

open Finset
open scoped BigOperators ZMod

namespace HarmoniousTrees.CompactDense

open DenseExact WeightedGreedy

noncomputable section

variable {n : ℕ} [NeZero n] {C : Type*} [Fintype C]

def productSiteDensity (μ : ZMod n → FiniteLaw C) (S : (ZMod n → C) → Finset (ZMod n))
    (z : ZMod n) : ℝ := (FiniteLaw.product μ).probability (fun x => z ∈ S x)

theorem local_product_card_tail (μ : ZMod n → FiniteLaw C) (S : (ZMod n → C) → Finset (ZMod n))
    (sites : ZMod n → Finset (ZMod n)) (K : ℕ) (hK : 0 < K)
    (hLocal : ∀ z, ∀ x y, (∀ s ∈ sites z, x s=y s) → (z ∈ S x ↔ z ∈ S y))
    (hUse : ∀ s, ((univ : Finset (ZMod n)).filter (fun z => s ∈ sites z)).card ≤ K)
    {t : ℝ} (ht : 0 ≤ t) (htK : t*K ≤ 1) (d : ℝ) :
    (FiniteLaw.product μ).probability
      (fun x => d ≤ |((S x).card : ℝ)-∑ z, productSiteDensity μ S z|) ≤
      2*Real.exp (-(t*d)+(n : ℝ)*(t*K)^2) := by
  let count (x : ZMod n → C) := ((S x).card : ℝ)
  have hCount (x : ZMod n → C) : successfulTrials univ (fun z y => z ∈ S y) x = S x := by
    ext z
    simp
  have hLip : CoordinateLipschitz count K := by
    simpa only [count,hCount] using local_trial_count_lipschitz univ sites (fun z x => z ∈ S x)
      (fun z _ => hLocal z) hUse
  have hMean : (FiniteLaw.product μ).expect count = ∑ z, productSiteDensity μ S z := by
    simpa only [count,hCount,productSiteDensity] using
      expected_trial_count (FiniteLaw.product μ) univ (fun z x => z ∈ S x)
  have hh := product_bounded_difference_tail_variable μ count (show 0 < (K : ℝ) by exact_mod_cast hK)
    ht htK hLip d
  simpa only [hMean,count,ZMod.card] using hh

private theorem dft_weighted_membership (S : (ZMod n → C) → Finset (ZMod n))
    (x : ZMod n → C) (k : ZMod n) (L : ℂ →+ ℝ) :
    L (𝓕 (fun z => (indicator (S x) z : ℂ)) k) =
      weightedTrialCount univ (fun z y => z ∈ S y) (fun z => L (ZMod.stdAddChar (-(z*k)))) x := by
  classical
  rw [ZMod.dft_apply,map_sum,weightedTrialCount]
  apply sum_congr rfl
  intro z _
  by_cases h : z ∈ S x <;> simp [indicator,h]

theorem local_product_fourier_tail (μ : ZMod n → FiniteLaw C) (S : (ZMod n → C) → Finset (ZMod n))
    (sites : ZMod n → Finset (ZMod n)) (K : ℕ) (hK : 0 < K)
    (hLocal : ∀ z, ∀ x y, (∀ s ∈ sites z, x s=y s) → (z ∈ S x ↔ z ∈ S y))
    (hUse : ∀ s, ((univ : Finset (ZMod n)).filter (fun z => s ∈ sites z)).card ≤ K)
    (k : ZMod n) {t : ℝ} (ht : 0 ≤ t) (htK : t*K ≤ 1) (d : ℝ) :
    (FiniteLaw.product μ).probability
      (fun x => 2*d ≤ ‖𝓕 (fun z => (indicator (S x) z : ℂ)) k -
        𝓕 (fun z => (productSiteDensity μ S z : ℂ)) k‖) ≤
      4*Real.exp (-(t*d)+(n : ℝ)*(t*K)^2) := by
  let law := FiniteLaw.product μ
  let c (z : ZMod n) : ℂ := ZMod.stdAddChar (-(z*k))
  let mean := 𝓕 (fun z => (productSiteDensity μ S z : ℂ)) k
  let F (x : ZMod n → C) := 𝓕 (fun z => (indicator (S x) z : ℂ)) k - mean
  have hNorm (z : ZMod n) : ‖c z‖ = 1 := by simp only [c,ZMod.stdAddChar_apply,Circle.norm_coe]
  have hTail (L : ℂ →+ ℝ) (hL : ∀ z, |L z| ≤ ‖z‖)
      (hMul : ∀ (r : ℝ) (z : ℂ), L ((r : ℂ)*z)=r*L z) :
      law.probability (fun x => d ≤ |L (F x)|) ≤ 2*Real.exp (-(t*d)+(n : ℝ)*(t*K)^2) := by
    let count := weightedTrialCount univ (fun z x => z ∈ S x) (fun z => L (c z))
    have hWeight (z : ZMod n) (_ : z ∈ univ) : |L (c z)| ≤ 1 := (hL _).trans_eq (hNorm z)
    have hLip : CoordinateLipschitz count K :=
      weighted_local_trial_count_lipschitz univ sites _ _ hWeight (fun z _ => hLocal z) hUse
    have hExpect : law.expect count=L mean := by
      dsimp only [count]
      rw [expected_weighted_trial_count]
      change _ = L (𝓕 (fun z => (productSiteDensity μ S z : ℂ)) k)
      rw [ZMod.dft_apply,map_sum]
      apply sum_congr rfl
      intro z _
      change L (c z)*productSiteDensity μ S z = L (c z*(productSiteDensity μ S z : ℂ))
      rw [mul_comm (c z),hMul,mul_comm]
    have hEq (x : ZMod n → C) : count x - law.expect count = L (F x) := by
      rw [hExpect,map_sub]
      exact congrArg (fun y => y-L mean) (dft_weighted_membership S x k L).symm
    have hh := product_bounded_difference_tail_variable μ count (show 0 < (K : ℝ) by exact_mod_cast hK)
      ht htK hLip d
    change law.probability (fun x => d ≤ |count x-law.expect count|) ≤ _ at hh
    simpa only [hEq,ZMod.card] using hh
  have hR := hTail Complex.reAddGroupHom Complex.abs_re_le_norm (fun r z => by simp)
  have hI := hTail Complex.imAddGroupHom Complex.abs_im_le_norm (fun r z => by simp)
  have hEvent (x : ZMod n → C) (hx : 2*d ≤ ‖F x‖) : d ≤ |(F x).re| ∨ d ≤ |(F x).im| := by
    by_contra! h
    linarith [Complex.norm_le_abs_re_add_abs_im (F x)]
  exact (FiniteLaw.probability_mono law hEvent).trans
    ((FiniteLaw.probability_or_le law _ _).trans ((add_le_add hR hI).trans_eq (by ring)))

end

end HarmoniousTrees.CompactDense
