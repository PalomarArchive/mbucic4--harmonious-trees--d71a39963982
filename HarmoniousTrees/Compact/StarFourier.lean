module

public import HarmoniousTrees.Compact.StarLocality
public import HarmoniousTrees.Compact.DenseProductStatistics

@[expose] public section

/-! After thinning, the free label and color sets have Fourier concentration. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

open DenseExact WeightedGreedy CyclicConvolution

noncomputable section

variable {n : ℕ} [NeZero n] {C : Type*} [Fintype C]

theorem star_free_fourier_tails (μ : FiniteLaw C) (A D : (ZMod n → C) → Finset (ZMod n))
    (π : ZMod n ≃ ZMod n) (sitesA sitesD : ZMod n → Finset (ZMod n)) (Ka Kd : ℕ)
    (hLocalA : ∀ u x y, (∀ s ∈ sitesA u, x s=y s) → (u ∈ A x ↔ u ∈ A y))
    (hLocalD : ∀ u x y, (∀ s ∈ sitesD u, x s=y s) → (u ∈ D x ↔ u ∈ D y))
    (hUseA : ∀ s, ((univ : Finset (ZMod n)).filter (fun u => s ∈ sitesA u)).card ≤ Ka)
    (hUseD : ∀ s, ((univ : Finset (ZMod n)).filter (fun u => s ∈ sitesD u)).card ≤ Kd)
    {p a d : ℝ} (hp : 0 ≤ p)
    (hA : ∀ x, (FiniteLaw.product (fun _ : ZMod n => μ)).probability (fun draw => x ∈ A draw)=a)
    (hD : ∀ x, (FiniteLaw.product (fun _ : ZMod n => μ)).probability (fun draw => x ∈ D draw)=d)
    (hRoom : p+a+d ≤ 1) :
    ∃ coins : ZMod n → FiniteLaw Bool,
      let laws (x : ZMod n) := μ.pair (coins x)
      let law := FiniteLaw.product laws
      let K := 1+Ka+Kd
      (∀ x, law.probability (fun z => x ∈ starSample A D π z)=p) ∧
      ∀ (k : ZMod n), k ≠ 0 → ∀ (t ε : ℝ), 0 ≤ t → t*K ≤ 1 →
        (law.probability (fun z => 2*ε ≤ ‖𝓕 (fun x => (indicator (starFreeLabels A D π z) x : ℂ)) k‖) ≤
          4*Real.exp (-(t*ε)+(n : ℝ)*(t*K)^2)) ∧
        (law.probability (fun z => 2*ε ≤ ‖𝓕 (fun x => (indicator (starFreeColours A D π z) x : ℂ)) k‖) ≤
          4*Real.exp (-(t*ε)+(n : ℝ)*(t*K)^2)) := by
  let raw := FiniteLaw.product (fun _ : ZMod n => μ)
  obtain ⟨coins,hJ,hV,hC⟩ := star_thinning_product_law raw A D π hp
    (star_eligibility_lower raw A D π (fun x => (hA x).le) (fun x => (hD x).le) hRoom)
  let laws (x : ZMod n) := μ.pair (coins x)
  let law := FiniteLaw.product laws
  let K := 1+Ka+Kd
  have hMap : law.map splitProductDraw = raw.pair (FiniteLaw.product coins) :=
    split_paired_product_law _ _
  have hJ' (x : ZMod n) : law.probability (fun z => x ∈ starSample A D π z)=p := by
    change law.probability (fun z => x ∈ starPositions A D π (splitProductDraw z))=p
    rw [← FiniteLaw.probability_map law splitProductDraw (fun z => x ∈ starPositions A D π z),hMap]
    exact hJ x
  have hVC (x : ZMod n) : productSiteDensity laws (starFreeLabels A D π) x = 1-a-p := by
    unfold productSiteDensity
    simp only [starFreeLabels,starSample]
    rw [← FiniteLaw.probability_map law splitProductDraw
      (fun z => x ∈ univ \ (A z.1 ∪ starPositions A D π z)),hMap,hV x,hA x]
  have hCC (x : ZMod n) : productSiteDensity laws (starFreeColours A D π) x = 1-d-p := by
    unfold productSiteDensity
    simp only [starFreeColours,starSample]
    rw [← FiniteLaw.probability_map law splitProductDraw
      (fun z => x ∈ univ \ (D z.1 ∪ (starPositions A D π z).map π.toEmbedding)),hMap,hC x,hD x]
  let sites := starInputSites sitesA sitesD π
  have hUses (s : ZMod n) : ((univ : Finset (ZMod n)).filter (fun u => s ∈ sites u)).card ≤ K :=
    star_input_site_uses sitesA sitesD π hUseA hUseD s
  have hReindex (s : ZMod n) : ((univ : Finset (ZMod n)).filter (fun u => s ∈ sites (π.symm u))).card ≤ K := by
    have hSet : ((univ : Finset (ZMod n)).filter (fun u => s ∈ sites (π.symm u))) =
        ((univ : Finset (ZMod n)).filter (fun u => s ∈ sites u)).map π.toEmbedding := by
      ext u
      simp only [mem_map_equiv,mem_filter,mem_univ,true_and]
    rw [hSet,card_map]
    exact hUses s
  have hVLocal (u : ZMod n) (x y : ZMod n → C × Bool) (h : ∀ s ∈ sites u, x s=y s) :
      u ∈ starFreeLabels A D π x ↔ u ∈ starFreeLabels A D π y :=
    (star_sample_local A D sitesA sitesD π hLocalA hLocalD u x y h).2.1
  have hCLocal (u : ZMod n) (x y : ZMod n → C × Bool) (h : ∀ s ∈ sites (π.symm u), x s=y s) :
      u ∈ starFreeColours A D π x ↔ u ∈ starFreeColours A D π y := by
    simpa only [Equiv.apply_symm_apply] using (star_sample_local A D sitesA sitesD π hLocalA hLocalD
      (π.symm u) x y h).2.2
  refine ⟨coins,hJ',fun k hk t ε ht htK => ⟨?_,?_⟩⟩
  · have hTail := local_product_fourier_tail laws (starFreeLabels A D π) sites K
      (by dsimp only [K]; omega) hVLocal hUses k ht htK ε
    simpa only [hVC,dft_constant,hk,ite_false,sub_zero] using hTail
  · have hTail := local_product_fourier_tail laws (starFreeColours A D π) (sites ∘ π.symm) K
      (by dsimp only [K]; omega) hCLocal hReindex k ht htK ε
    simpa only [hCC,dft_constant,hk,ite_false,sub_zero] using hTail

end

end HarmoniousTrees.CompactDense
