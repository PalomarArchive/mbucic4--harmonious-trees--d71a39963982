module

public import HarmoniousTrees.Compact.StarFourier
public import HarmoniousTrees.Compact.StarQuotaError

@[expose] public section

/-! The two free sets and all star allocations obey their bounds for the same thinning. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

open DenseExact WeightedGreedy CyclicConvolution

noncomputable section

variable {n : ℕ} [NeZero n] {C J : Type*} [Fintype C] [Nonempty C] [DecidableEq J]

def starQuotaError (active : Finset J) (blocks : J → Finset (ZMod n)) (quota : J → ℕ)
    (retained : Finset (ZMod n)) : ℝ :=
  ∑ j ∈ active, |(((blocks j) ∩ retained).card : ℝ)-quota j|

def StarSampleGood (A D : (ZMod n → C) → Finset (ZMod n)) (π : ZMod n ≃ ZMod n)
    (active : Finset J) (blocks : J → Finset (ZMod n)) (quota : J → ℕ) (d E : ℝ)
    (draw : ZMod n → C) (coins : ZMod n → Bool) : Prop :=
  let R := starPositions A D π (draw,coins)
  let V := univ \ (A draw ∪ R)
  let U := univ \ (D draw ∪ R.map π.toEmbedding)
  starQuotaError active blocks quota R < E ∧
    ∀ k : ZMod n, k ≠ 0 → ‖𝓕 (fun x => (indicator V x : ℂ)) k‖ < 2*d ∧
      ‖𝓕 (fun x => (indicator U x : ℂ)) k‖ < 2*d

private theorem probability_ge_bound {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (f : Ω → ℝ)
    (hNonneg : ∀ x, 0 ≤ f x) {E : ℝ} (hE : 0 < E) :
    μ.probability (fun x => E ≤ f x) ≤ μ.expect f/E := by
  apply (le_div_iff₀ hE).mpr
  rw [FiniteLaw.probability,FiniteLaw.expect,Finset.sum_mul]
  apply sum_le_sum
  intro x _
  by_cases h : E ≤ f x
  · rw [ite_eq_left h]
    exact mul_le_mul_of_nonneg_left h (μ.nonnegative x)
  · rw [ite_eq_right h,zero_mul]
    exact mul_nonneg (μ.nonnegative x) (hNonneg x)

theorem star_certificate_failure (μ : FiniteLaw C) (A D : (ZMod n → C) → Finset (ZMod n))
    (π : ZMod n ≃ ZMod n) (sitesA sitesD : ZMod n → Finset (ZMod n)) (Ka Kd La Ld : ℕ)
    (hLocalA : ∀ u x y, (∀ s ∈ sitesA u, x s=y s) → (u ∈ A x ↔ u ∈ A y))
    (hLocalD : ∀ u x y, (∀ s ∈ sitesD u, x s=y s) → (u ∈ D x ↔ u ∈ D y))
    (hUseA : ∀ s, ((univ : Finset (ZMod n)).filter (fun u => s ∈ sitesA u)).card ≤ Ka)
    (hUseD : ∀ s, ((univ : Finset (ZMod n)).filter (fun u => s ∈ sitesD u)).card ≤ Kd)
    (hSitesA : ∀ u, (sitesA u).card ≤ La) (hSitesD : ∀ u, (sitesD u).card ≤ Ld)
    {p a d : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hA : ∀ x, (FiniteLaw.product (fun _ : ZMod n => μ)).probability (fun draw => x ∈ A draw)=a)
    (hD : ∀ x, (FiniteLaw.product (fun _ : ZMod n => μ)).probability (fun draw => x ∈ D draw)=d)
    (hRoom : p+a+d ≤ 1) (active : Finset J) (blocks : J → Finset (ZMod n))
    (hTotal : ∑ j ∈ active, (blocks j).card ≤ n) (quota : J → ℕ)
    (hRound : ∀ j ∈ active, |((blocks j).card : ℝ)*p-quota j| ≤ 1)
    {t ε E : ℝ} (ht : 0 ≤ t) (htK : t*(1+Ka+Kd) ≤ 1) (hE : 0 < E) :
    (FiniteLaw.product (fun _ : ZMod n => μ)).probability
      (fun draw => ¬∃ coins, StarSampleGood A D π active blocks quota ε E draw coins) ≤
      8*(n : ℝ)*Real.exp (-(t*ε)+(n : ℝ)*(t*(1+Ka+Kd))^2)+
        (Real.sqrt ((↑((1+La+Ld)*(1+Ka+Kd) : ℕ) : ℝ)*active.card*n)+active.card)/E := by
  let raw := FiniteLaw.product (fun _ : ZMod n => μ)
  obtain ⟨coins,hMean,hFourier⟩ := star_free_fourier_tails μ A D π sitesA sitesD Ka Kd hLocalA hLocalD hUseA hUseD
    hp hA hD hRoom
  let laws (x : ZMod n) := μ.pair (coins x)
  let law := FiniteLaw.product laws
  let K : ℕ := 1+Ka+Kd
  let L : ℕ := 1+La+Ld
  have htK' : t*(K : ℝ) ≤ 1 := by simpa only [K,Nat.cast_add,Nat.cast_one] using htK
  let sites := starInputSites sitesA sitesD π
  let footprint (u : ZMod n) := (univ : Finset (ZMod n)).filter (fun v => u ∈ sites v)
  let near (u : ZMod n) := (sites u).biUnion footprint
  have hFoot (u : ZMod n) : (footprint u).card ≤ K := star_input_site_uses sitesA sitesD π hUseA hUseD u
  have hSites (u : ZMod n) : (sites u).card ≤ L := by
    have hCount := (card_insert_le u (sitesA u ∪ sitesD (π u))).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add (hSitesA u) (hSitesD (π u)))) 1)
    change (sites u).card ≤ _ at hCount
    dsimp only [L]
    omega
  have hNear (u : ZMod n) : (near u).card ≤ L*K := by
    exact card_biUnion_le.trans ((sum_le_sum (fun v _ => hFoot v)).trans (by
      rw [sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right _ (hSites u)))
  let event (u : ZMod n) (x : ZMod n → C × Bool) : Prop := u ∈ starSample A D π x
  have hIndependent (u v : ZMod n) (h : v ∉ near u) :
      law.probability (fun x => event u x ∧ event v x)=p*p := by
    have hDisj : Disjoint (sites u) (sites v) :=
      disjoint_left.mpr (fun s hs hs' => h (mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨mem_univ _,hs'⟩⟩))
    have hEq (w : ZMod n) (x y : ZMod n → C × Bool) (h : ∀ s ∈ sites w, x s=y s) :
        event w x ↔ event w y := (star_sample_local A D sitesA sitesD π hLocalA hLocalD w x y h).1
    have hProd := independent_of_disjoint_product_sites laws (sites u) (sites v) hDisj (event u) (event v) (hEq u) (hEq v)
    change law.probability (fun x => event u x ∧ event v x) = law.probability (event u)*law.probability (event v) at hProd
    rw [show law.probability (event u)=p from hMean u,show law.probability (event v)=p from hMean v] at hProd
    exact hProd
  have hExpected := expected_star_quota_errors law active blocks n hTotal quota event near (L*K) hp hp'
    hMean hNear hIndependent hRound
  let err (x : ZMod n → C × Bool) := starQuotaError active blocks quota (starSample A D π x)
  have hError (x : ZMod n → C × Bool) : err x =
      ∑ j ∈ active, |(((blocks j).filter (fun u => event u x)).card : ℝ)-quota j| := by
    unfold err starQuotaError
    apply sum_congr rfl
    intro j _
    rw [filter_mem_eq_inter]
  have hBadCount : law.probability (fun x => E ≤ err x) ≤
      (Real.sqrt ((↑(L*K : ℕ) : ℝ)*active.card*n)+active.card)/E :=
    (probability_ge_bound law err (fun x => sum_nonneg (fun _ _ => abs_nonneg _)) hE).trans
      (div_le_div_of_nonneg_right (by
        convert hExpected using 1
        congr 1
        funext ω
        rw [hError]
        apply sum_congr rfl
        intro j _
        apply congrArg (fun S : Finset (ZMod n) => |(S.card : ℝ)-quota j|)
        ext u
        simp only [mem_filter]) hE.le)
  let fail (k : ZMod n) (x : ZMod n → C × Bool) : Prop := k ≠ 0 ∧
    (2*ε ≤ ‖𝓕 (fun u => (indicator (starFreeLabels A D π x) u : ℂ)) k‖ ∨
      2*ε ≤ ‖𝓕 (fun u => (indicator (starFreeColours A D π x) u : ℂ)) k‖)
  let B := Real.exp (-(t*ε)+(n : ℝ)*(t*(K : ℝ))^2)
  have hFail (k : ZMod n) : law.probability (fail k) ≤ 8*B := by
    by_cases hk : k=0
    · simp [fail,hk,FiniteLaw.probability,B,Real.exp_nonneg]
    · obtain ⟨hV,hC⟩ := hFourier k hk t ε ht htK'
      refine (FiniteLaw.probability_mono law (fun x h => h.2)).trans
        ((FiniteLaw.probability_or_le law _ _).trans ((add_le_add hV hC).trans_eq ?_))
      change 4*B+4*B=8*B
      ring
  have hFreq : law.probability (fun x => ∃ k, fail k x) ≤ 8*(n : ℝ)*B := by
    refine (law.probability_exists_le_sum fail).trans ((sum_le_sum (fun k _ => hFail k)).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul,card_univ,ZMod.card]
    ring
  let good (draw : ZMod n → C) (noise : ZMod n → Bool) := StarSampleGood A D π active blocks quota ε E draw noise
  have hBad : law.probability (fun x => ¬good (splitProductDraw x).1 (splitProductDraw x).2) ≤
      8*(n : ℝ)*B+(Real.sqrt ((↑(L*K : ℕ) : ℝ)*active.card*n)+active.card)/E := by
    apply (FiniteLaw.probability_mono law (F := fun x => (∃ k, fail k x) ∨ E ≤ err x) ?_).trans
      ((FiniteLaw.probability_or_le law _ _).trans (add_le_add hFreq hBadCount))
    intro x h
    by_contra! hAll
    apply h
    exact ⟨hAll.2,fun k hk => ⟨not_le.mp (fun hh => hAll.1 k ⟨hk,Or.inl hh⟩),
      not_le.mp (fun hh => hAll.1 k ⟨hk,Or.inr hh⟩)⟩⟩
  have hMap : law.map splitProductDraw = raw.pair (FiniteLaw.product coins) := split_paired_product_law _ _
  have hPush : (raw.pair (FiniteLaw.product coins)).probability (fun x => ¬good x.1 x.2) ≤
      8*(n : ℝ)*B+(Real.sqrt ((↑(L*K : ℕ) : ℝ)*active.card*n)+active.card)/E := by
    rwa [← hMap,FiniteLaw.probability_map]
  exact (unavailable_second_probability_le raw (FiniteLaw.product coins) good).trans
    (by simpa only [B,L,K,Nat.cast_add,Nat.cast_one] using hPush)

end

end HarmoniousTrees.CompactDense
