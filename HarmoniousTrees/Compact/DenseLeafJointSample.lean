module

public import HarmoniousTrees.Compact.RobustLeafSample
public import HarmoniousTrees.Compact.DenseStarModels
public import HarmoniousTrees.Compact.StarCertificate
public import HarmoniousTrees.Compact.DenseStarScales
public import HarmoniousTrees.Compact.DenseRepairScales

@[expose] public section

/-! Use one leaf sample for the preliminary quotas, local fixes, and robust closing matching. -/

open Finset Filter
open scoped BigOperators Classical ZMod Topology

namespace HarmoniousTrees.CompactDense

open DenseExact WeightedGreedy

noncomputable section

theorem fourier_uniform_failure {n : ℕ} [NeZero n] {Ω : Type*} [Fintype Ω] (law : FiniteLaw Ω)
    (X : Ω → Finset (ZMod n)) (d E : ℝ) (hE : 0 ≤ E)
    (hTail : ∀ k : ZMod n, k ≠ 0 → law.probability
      (fun x => 2*d ≤ ‖𝓕 (fun u => (indicator (X x) u : ℂ)) k‖) ≤ E) :
    law.probability (fun x => ¬∀ k : ZMod n, k ≠ 0 → ‖𝓕 (fun u => (indicator (X x) u : ℂ)) k‖ < 2*d) ≤
      (n : ℝ)*E := by
  let event (k : ZMod n) (x : Ω) : Prop := k ≠ 0 ∧ 2*d ≤ ‖𝓕 (fun u => (indicator (X x) u : ℂ)) k‖
  have hBound (k : ZMod n) : law.probability (event k) ≤ E := by
    by_cases hk : k=0
    · simp [event,hk,FiniteLaw.probability,hE]
    · exact (law.probability_mono (fun _ h => h.2)).trans (hTail k hk)
  have hEq : (fun x => ¬∀ k : ZMod n, k ≠ 0 → ‖𝓕 (fun u => (indicator (X x) u : ℂ)) k‖ < 2*d) =
      (fun x => ∃ k, event k x) := by funext x; simp [event,not_lt]
  rw [hEq]
  exact (law.probability_exists_le_sum event).trans ((sum_le_sum (fun k _ => hBound k)).trans_eq
    (by simp only [sum_const,nsmul_eq_mul,card_univ,ZMod.card]))

set_option maxHeartbeats 700000 in
theorem eventually_dense_leaf_joint_sample {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n] {J : Type} [_dJ : DecidableEq J],
    let N : ℝ := n
    let p := (denseFinalSize n b : ℝ)/N
    let d := N^(1/2+b)
    let E := N^(1-100*b)
    ∀ (common : Bool) (π : ZMod n ≃ ZMod n) (active : Finset J) (blocks : J → Finset (ZMod n))
      (quota : J → ℕ) (r : ℝ),
      0 ≤ r → r+2*p+(if common then 2*p else p) ≤ 1 →
      (active.card : ℝ) ≤ 4*N^(1-300*b) → (∑ j ∈ active, (blocks j).card) ≤ n →
      (∀ j ∈ active, |((blocks j).card : ℝ)*r-quota j| ≤ 1) →
      ∃ (draw : ZMod n → Fin 3) (coins : ZMod n → Bool),
        LeafMenuSuccess p draw ∧ DenseExactSampleGood (leafZeroSumModel draw) b ∧
          (∀ i, |((leafModel draw i).card : ℝ)-denseFinalSize n b| ≤ (n : ℝ)^(3/5 : ℝ)) ∧
          HeldLeafSuccess (K := heldLeafSlopeLimit n b) p draw ∧
          StarSampleGood leafReservedLabels (leafReservedColours common) π active blocks quota d E draw coins ∧
          ∀ k : ZMod n, k ≠ 0 → ‖𝓕 (fun u => (indicator (leafModel draw 0) u : ℂ)) k‖ < 2*d := by
  filter_upwards [eventually_robust_leaf_sample_and hb hb',eventually_dense_final_size hb hb',
    eventually_dense_star_tail hb hb' (K := 3) (D := 9) (by norm_num) (by norm_num),
    eventually_dense_held_leaf_scale hb hb',eventually_ge_atTop (1 : ℕ)] with n hRobust hFinal hStarScales hHeldScales hn
  intro inst J dJ N p d E common π active blocks quota r hr hRoom hActive hTotal hRound
  have hn₀ : 0 < n := by omega
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast hn₀
  have hpLow := (dense_final_probability_bounds hn₀ hFinal.1 hFinal.2.1).1
  let t := d/(2*N*3^2)
  let T := Real.exp (-(t*d)+N*(t*3)^2)
  obtain ⟨ht,htK,hE,hScale⟩ := hStarScales
  have hBound : 8*N*T+(Real.sqrt (9*(active.card : ℝ)*N)+active.card)/E ≤ 1/8 :=
    hScale active.card (by positivity) hActive
  have hExp : 8*N*T ≤ 1/8 := by
    have h := hScale 0 le_rfl (by positivity)
    simpa only [mul_zero,zero_mul,Real.sqrt_zero,add_zero,zero_div] using h
  let H (draw : ZMod n → Fin 3) :=
    HeldLeafSuccess (K := heldLeafSlopeLimit n b) p draw ∧
      (∃ coins, StarSampleGood leafReservedLabels (leafReservedColours common) π active blocks quota d E draw coins) ∧
      ∀ k : ZMod n, k ≠ 0 → ‖𝓕 (fun u => (indicator (leafModel draw 0) u : ℂ)) k‖ < 2*d
  have hExtra (hp : 0 ≤ p) (hp' : p ≤ 1/4) :
      (FiniteLaw.product (fun _ : ZMod n => exteriorLaw p hp hp')).probability (fun draw => ¬H draw) ≤ 1/2 := by
    let μ := exteriorLaw p hp hp'
    let law := FiniteLaw.product (fun _ : ZMod n => μ)
    let sites (x : ZMod n) : Finset (ZMod n) := {x}
    have hSite (x : ZMod n) : (sites x).card ≤ 1 := (card_singleton _).le
    have hUse (y : ZMod n) : ((univ : Finset (ZMod n)).filter (fun x => y ∈ sites x)).card ≤ 1 := by
      have hSet : ((univ : Finset (ZMod n)).filter (fun x => y ∈ sites x))={y} := by ext x; simp [sites,eq_comm]
      rw [hSet,card_singleton]
    have hD := star_certificate_failure (ε := d) μ leafReservedLabels (leafReservedColours common) π sites sites 1 1 1 1
      (fun u x y h => (leaf_reserved_local common u x y (h u (mem_singleton_self _))).1)
      (fun u x y h => (leaf_reserved_local common u x y (h u (mem_singleton_self _))).2)
      hUse hUse hSite hSite hr (by cases common <;> simp_all <;> linarith)
      (fun x => (leaf_reserved_marginals hp hp' common x).1) (fun x => (leaf_reserved_marginals hp hp' common x).2)
      hRoom active blocks hTotal quota hRound ht (by norm_num at htK ⊢; exact htK) hE
    have hDSmall : law.probability (fun draw => ¬∃ coins,
        StarSampleGood leafReservedLabels (leafReservedColours common) π active blocks quota d E draw coins) ≤ 1/8 :=
      hD.trans (by norm_num [N,t,T] at hBound ⊢; exact hBound)
    have hHeld : law.probability (fun draw => ¬HeldLeafSuccess (K := heldLeafSlopeLimit n b) p draw) ≤ 1/8 :=
      (held_leaf_catalogue_failure hp hp').trans (hHeldScales p hpLow hp').1
    have htSmall : t ≤ 1 := by change t*3 ≤ 1 at htK; linarith
    have hFour := fourier_uniform_failure law (fun draw => leafModel draw 0) d
      (4*Real.exp (-(t*d)+N*t^2)) (by positivity) (leaf_card_and_fourier_tails hp hp' 0 ht htSmall d).2
    have hFourSmall : law.probability (fun draw => ¬∀ k : ZMod n, k ≠ 0 →
        ‖𝓕 (fun u => (indicator (leafModel draw 0) u : ℂ)) k‖ < 2*d) ≤ 1/8 := by
      refine hFour.trans (le_trans ?_ hExp)
      have hE' : Real.exp (-(t*d)+N*t^2) ≤ T := Real.exp_le_exp.mpr (by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg t]) hN.le))
      change N*(4*Real.exp (-(t*d)+N*t^2)) ≤ 8*N*T
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE' (by norm_num)) hN.le).trans
        (by nlinarith [mul_nonneg hN.le (show 0 ≤ T from Real.exp_nonneg _)])
    rw [show (fun draw => ¬H draw) = (fun draw => ¬HeldLeafSuccess (K := heldLeafSlopeLimit n b) p draw ∨
      (¬∃ coins, StarSampleGood leafReservedLabels (leafReservedColours common) π active blocks quota d E draw coins) ∨
      ¬∀ k : ZMod n, k ≠ 0 → ‖𝓕 (fun u => (indicator (leafModel draw 0) u : ℂ)) k‖ < 2*d) from
        funext (fun _ => propext (by unfold H; tauto))]
    exact (law.probability_or_le _ _).trans
      ((add_le_add hHeld ((law.probability_or_le _ _).trans (add_le_add hDSmall hFourSmall))).trans (by norm_num))
  obtain ⟨draw,hMenu,hExact,hSizes,hHeld,⟨coins,hStar⟩,hFour⟩ := hRobust H hExtra
  exact ⟨draw,coins,hMenu,hExact,hSizes,hHeld,hStar,hFour⟩

end

end HarmoniousTrees.CompactDense
