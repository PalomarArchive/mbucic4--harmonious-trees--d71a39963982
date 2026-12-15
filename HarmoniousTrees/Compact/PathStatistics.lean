module

public import HarmoniousTrees.Compact.PathMarginals
public import HarmoniousTrees.Compact.ExactRandomStats
public import HarmoniousTrees.Compact.ShiftedSites
public import HarmoniousTrees.Compact.AffineCatalogue

@[expose] public section

/-! Probability of a pair trial in the path model. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

open DenseExact WeightedGreedy
open scoped ZMod

noncomputable section

variable {n : ℕ} [NeZero n]

def pathZeroSumModel (steps used colorSteps : Finset (ZMod n)) (draw : ZMod n → PathCoin) : CyclicParts n :=
  flipThird (pathModel steps used colorSteps draw)

def pathSite (i : Fin 3) (x : ZMod n) := if i=2 then -x else x

theorem mem_path_zero_sum (steps used colorSteps : Finset (ZMod n)) (draw : ZMod n → PathCoin)
    (i : Fin 3) (x : ZMod n) :
    x ∈ pathZeroSumModel steps used colorSteps draw i ↔ pathSite i x ∈ pathModel steps used colorSteps draw i := by
  fin_cases i <;> simp [pathZeroSumModel,pathSite,flipThird,mem_negateSet]

theorem path_membership_local_sites (steps used colorSteps : Finset (ZMod n))
    (hUsed : used ⊆ steps) (i : Fin 3) (x : ZMod n) (u v : ZMod n → PathCoin)
    (h : ∀ s ∈ shiftedSites (pathFootprintOffsets steps colorSteps) (pathSite i x), u s = v s) :
    x ∈ pathZeroSumModel steps used colorSteps u i ↔ x ∈ pathZeroSumModel steps used colorSteps v i := by
  rw [mem_path_zero_sum,mem_path_zero_sum]
  apply path_membership_local steps used colorSteps hUsed
  intro a ha
  exact h _ (mem_image_of_mem _ ha)

private theorem path_first_two_channels (steps used colorSteps : Finset (ZMod n))
    (i : Fin 3) (hi : i ≠ 2) (draw : ZMod n → PathCoin) (x : ZMod n) :
    x ∈ pathZeroSumModel steps used colorSteps draw i ↔
      x ∈ pathZeroSumModel steps used colorSteps (fun g => ((draw g).1,(draw g).2.1,false)) i := by
  fin_cases i
  · rfl
  · rfl
  · exact (hi rfl).elim

private theorem path_third_channel (steps used colorSteps : Finset (ZMod n))
    (draw : ZMod n → PathCoin) (x : ZMod n) :
    x ∈ pathZeroSumModel steps used colorSteps draw 2 ↔
      retainedMark colorSteps (fun g => (draw g).2.2) (-x) := by
  classical
  rw [mem_path_zero_sum]
  change -x ∈ univ.filter (retainedMark colorSteps (fun z => (draw z).2.2)) ↔ _
  simp

theorem path_pair_probability (steps used colorSteps : Finset (ZMod n))
    (hUsed : used ⊆ steps) {qx qy qz : ℝ} (hx : 0 ≤ qx) (hy : 0 ≤ qy) (hz : 0 ≤ qz)
    (hx' : qx ≤ 1/4) (hy' : qy ≤ 1/4) (hz' : qz ≤ 1/4)
    (i j : Fin 3) (hij : i ≠ j) (x y : ZMod n) (p : ℝ)
    (hChance : ∀ i x, (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
      (fun draw => x ∈ pathZeroSumModel steps used colorSteps draw i) = p)
    (hSep : i=2 ∨ j=2 ∨ Disjoint (shiftedSites (pathFootprintOffsets steps colorSteps) (pathSite i x))
      (shiftedSites (pathFootprintOffsets steps colorSteps) (pathSite j y))) :
    (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
      (fun draw => x ∈ pathZeroSumModel steps used colorSteps draw i ∧
        y ∈ pathZeroSumModel steps used colorSteps draw j) = p^2 := by
  let μ := bernoulliLaw qx hx hx'
  let ν := bernoulliLaw qy hy hy'
  let ρ := bernoulliLaw qz hz hz'
  let law := FiniteLaw.product (fun _ : ZMod n => μ.pair (ν.pair ρ))
  let A (l : Fin 3) (z : ZMod n) (draw : ZMod n → PathCoin) : Prop :=
    z ∈ pathZeroSumModel steps used colorSteps draw l
  have hFirstPair (l : Fin 3) (hl : l ≠ 2) (z w : ZMod n) :
      law.probability (fun d => A l z d ∧ A 2 w d) = law.probability (A l z) * law.probability (A 2 w) := by
    let first (f : ZMod n → Bool × Bool) := A l z (fun g => ((f g).1,(f g).2,false))
    let last (f : ZMod n → Bool) := retainedMark colorSteps f (-w)
    have hA : A l z = (fun draw => first (fun g => ((draw g).1,(draw g).2.1))) :=
      funext (fun draw => propext (path_first_two_channels steps used colorSteps l hl draw z))
    have hB : A 2 w = (fun draw => last (fun g => (draw g).2.2)) :=
      funext (fun draw => propext (path_third_channel steps used colorSteps draw w))
    rw [hA,hB]
    have hPair := product_last_channel_probability μ ν ρ first last
    have hOne := product_last_channel_probability μ ν ρ first (fun _ => True)
    have hTwo := product_last_channel_probability μ ν ρ (fun _ => True) last
    simp only [true_and,and_true,FiniteLaw.probability_true,one_mul,mul_one] at hOne hTwo
    have hOne' : law.probability (fun draw => first (fun g => ((draw g).1,(draw g).2.1))) =
        (FiniteLaw.product (fun _ : ZMod n => μ.pair ν)).probability first := hOne
    have hTwo' : law.probability (fun draw => last (fun g => (draw g).2.2)) =
        (FiniteLaw.product (fun _ : ZMod n => ρ)).probability last := hTwo
    rw [hOne',hTwo']
    exact hPair
  have hProduct : law.probability (fun draw => A i x draw ∧ A j y draw) =
      law.probability (A i x) * law.probability (A j y) := by
    rcases hSep with rfl | rfl | hDisj
    · have hJ : j ≠ 2 := hij.symm
      rw [show (fun draw => A 2 x draw ∧ A j y draw) = (fun draw => A j y draw ∧ A 2 x draw) from
        funext (fun draw => propext and_comm)]
      rw [hFirstPair j hJ y x, mul_comm]
    · exact hFirstPair i hij x y
    · exact independent_of_disjoint_sites (μ.pair (ν.pair ρ)) _ _ hDisj _ _
        (path_membership_local_sites steps used colorSteps hUsed i x)
        (path_membership_local_sites steps used colorSteps hUsed j y)
  change law.probability (fun draw => A i x draw ∧ A j y draw) = _
  rw [hProduct,show law.probability (A i x) = p from hChance i x,
    show law.probability (A j y) = p from hChance j y, pow_two]

private theorem count_path_affine_reads (offsets : Finset (ZMod n))
    {k : ℤ} (hk : k ≠ 0) (c s : ZMod n) :
    ((univ : Finset (ZMod n)).filter (fun x => s ∈ shiftedSites offsets ((k : ZMod n)*x+c))).card ≤
      offsets.card*k.natAbs := by
  classical
  have hSet (x : ZMod n) : shiftedSites offsets ((k : ZMod n)*x+c) =
      affineSites ({()} : Finset Unit) (fun _ => k) (fun _ => c) (fun _ => offsets) x := by
    ext y
    simp [shiftedSites,affineSites]
  simp_rw [hSet]
  simpa only [sum_singleton] using count_affine_site_uses ({()} : Finset Unit) (fun _ => k)
    (fun _ => c) (fun _ => offsets) (fun _ _ => hk) univ s

theorem path_pair_tail (steps used colorSteps : Finset (ZMod n)) (hUsed : used ⊆ steps)
    {qx qy qz : ℝ} (hx : 0 ≤ qx) (hy : 0 ≤ qy) (hz : 0 ≤ qz)
    (hx' : qx ≤ 1/4) (hy' : qy ≤ 1/4) (hz' : qz ≤ 1/4)
    (i j : Fin 3) (hij : i ≠ j) (a : ZMod n)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hChance : ∀ i x, (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
      (fun draw => x ∈ pathZeroSumModel steps used colorSteps draw i) = p)
    {t : ℝ} (ht : 0 ≤ t) (d : ℝ) :
    let C := (pathFootprintOffsets steps colorSteps).card
    t*(2*(C : ℝ)) ≤ 1 →
    (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
      (fun draw => d+2*(C : ℝ)^2 ≤
        |((pairsFor (pathZeroSumModel steps used colorSteps draw) i j a).card : ℝ)-n*p^2|) ≤
      2*Real.exp (-(t*d)+(n : ℝ)*(t*(2*(C : ℝ)))^2) := by
  classical
  dsimp only
  intro ht'
  let offsets := pathFootprintOffsets steps colorSteps
  let C := offsets.card
  let F (x : ZMod n) := shiftedSites offsets (pathSite i x) ∪ shiftedSites offsets (pathSite j (-a-x))
  let E (x : ZMod n) (draw : ZMod n → PathCoin) :=
    x ∈ pathZeroSumModel steps used colorSteps draw i ∧ -a-x ∈ pathZeroSumModel steps used colorSteps draw j
  let exception := if i=2 ∨ j=2 then ∅ else overlappingPairSites offsets offsets a
  let μ := pathCoinLaw qx qy qz hx hy hz hx' hy' hz'
  let law := FiniteLaw.product (fun _ : ZMod n => μ)
  have hK : 0 < 2*C := by
    have hC : 0 < C := card_pos.mpr ⟨0,mem_insert_self _ _⟩
    omega
  have hException : (exception.card : ℝ) ≤ 2*(C : ℝ)^2 := by
    have hNat : exception.card ≤ 2*C^2 := by
      by_cases h : i=2 ∨ j=2
      · simp [exception,h]
      · simpa only [exception,ite_eq_right h,C,pow_two,mul_assoc] using
          count_overlapping_pair_sites offsets offsets a
    exact_mod_cast hNat
  have hUse (s : ZMod n) : ((univ : Finset (ZMod n)).filter (fun x => s ∈ F x)).card ≤ 2*C := by
    have hLeft : ((univ : Finset (ZMod n)).filter (fun x => s ∈ shiftedSites offsets (pathSite i x))).card ≤ C := by
      by_cases hi : i=2
      · simpa [pathSite,hi,C] using count_path_affine_reads offsets (show (-1 : ℤ) ≠ 0 by decide) 0 s
      · simpa [pathSite,hi,C] using count_path_affine_reads offsets (show (1 : ℤ) ≠ 0 by decide) 0 s
    have hRight : ((univ : Finset (ZMod n)).filter (fun x => s ∈ shiftedSites offsets (pathSite j (-a-x)))).card ≤ C := by
      by_cases hj : j=2
      · simpa [pathSite,hj,C,add_comm] using count_path_affine_reads offsets (show (1 : ℤ) ≠ 0 by decide) a s
      · simpa [pathSite,hj,C,sub_eq_add_neg,add_comm] using count_path_affine_reads offsets (show (-1 : ℤ) ≠ 0 by decide) (-a) s
    have hSet : ((univ : Finset (ZMod n)).filter (fun x => s ∈ F x)) =
        (univ.filter (fun x => s ∈ shiftedSites offsets (pathSite i x))) ∪
        (univ.filter (fun x => s ∈ shiftedSites offsets (pathSite j (-a-x)))) := by
      ext z
      simp only [F,mem_filter,mem_univ,mem_union,true_and]
    rw [hSet]
    exact (card_union_le _ _).trans (by omega)
  have hLocal (x : ZMod n) (u v : ZMod n → PathCoin) (h : ∀ s ∈ F x, u s = v s) : E x u ↔ E x v :=
    and_congr (path_membership_local_sites steps used colorSteps hUsed i x u v
      (fun s hs => h s (mem_union_left _ hs)))
      (path_membership_local_sites steps used colorSteps hUsed j (-a-x) u v (fun s hs => h s (mem_union_right _ hs)))
  have hP (x : ZMod n) (h : x ∉ exception) : law.probability (E x) = p^2 := by
    apply path_pair_probability steps used colorSteps hUsed hx hy hz hx' hy' hz' i j hij x (-a-x) p hChance
    by_cases hij₂ : i=2 ∨ j=2
    · rcases hij₂ with hi | hj
      · exact Or.inl hi
      · exact Or.inr (Or.inl hj)
    · apply Or.inr
      apply Or.inr
      have hi : i ≠ 2 := fun h => hij₂ (Or.inl h)
      have hj : j ≠ 2 := fun h => hij₂ (Or.inr h)
      have hGood : Disjoint (shiftedSites offsets x) (shiftedSites offsets (-a-x)) := by
        by_contra! hBad
        exact h (by simpa [exception,hij₂,overlappingPairSites] using hBad)
      simpa only [pathSite,ite_eq_right hi,ite_eq_right hj] using hGood
  have hEq (draw : ZMod n → PathCoin) :
      successfulTrials univ E draw = pairsFor (pathZeroSumModel steps used colorSteps draw) i j a := by
    ext x
    simp [E,pairsFor]
  have ht'' : t*((2*C : ℕ) : ℝ) ≤ 1 := by simpa only [Nat.cast_mul,Nat.cast_ofNat] using ht'
  have hTail := pair_count_tail_with_exceptions μ E F exception (2*C) hK hLocal hUse
    (sq_nonneg p) (by nlinarith : p^2 ≤ 1) hP ht ht'' d
  simp only [hEq,Nat.cast_mul,Nat.cast_ofNat] at hTail
  exact (FiniteLaw.probability_mono law (fun _ h => (add_le_add le_rfl hException).trans h)).trans hTail

theorem path_part_card_and_fourier_tails (steps used colorSteps : Finset (ZMod n)) (hUsed : used ⊆ steps)
    {qx qy qz : ℝ} (hx : 0 ≤ qx) (hy : 0 ≤ qy) (hz : 0 ≤ qz)
    (hx' : qx ≤ 1/4) (hy' : qy ≤ 1/4) (hz' : qz ≤ 1/4)
    (i : Fin 3) (p : ℝ)
    (hChance : ∀ x, (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
      (fun draw => x ∈ pathZeroSumModel steps used colorSteps draw i) = p)
    {t : ℝ} (ht : 0 ≤ t) (d : ℝ) :
    let D := (pathFootprintOffsets steps colorSteps).card
    let law := FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')
    t*D ≤ 1 →
    (law.probability (fun draw => d ≤ |((pathZeroSumModel steps used colorSteps draw i).card : ℝ)-n*p|) ≤
      2*Real.exp (-(t*d)+(n : ℝ)*(t*D)^2)) ∧
    (∀ k : ZMod n, k ≠ 0 → law.probability
      (fun draw => 2*d ≤ ‖𝓕 (fun x => (indicator (pathZeroSumModel steps used colorSteps draw i) x : ℂ)) k‖) ≤
      4*Real.exp (-(t*d)+(n : ℝ)*(t*D)^2)) := by
  classical
  dsimp only
  intro htD
  let offsets := pathFootprintOffsets steps colorSteps
  let D := offsets.card
  let sites (x : ZMod n) := shiftedSites offsets (pathSite i x)
  let μ := pathCoinLaw qx qy qz hx hy hz hx' hy' hz'
  have hD : 0 < D := card_pos.mpr ⟨0,mem_insert_self _ _⟩
  have hUse (s : ZMod n) : ((univ : Finset (ZMod n)).filter (fun x => s ∈ sites x)).card ≤ D := by
    by_cases hi : i=2
    · simpa [sites,pathSite,hi,D] using count_path_affine_reads offsets (show (-1 : ℤ) ≠ 0 by decide) 0 s
    · simpa [sites,pathSite,hi,D] using count_path_affine_reads offsets (show (1 : ℤ) ≠ 0 by decide) 0 s
  exact ⟨local_part_card_tail μ _ sites D hD
      (fun z u v => path_membership_local_sites steps used colorSteps hUsed i z u v) hUse hChance ht htD d,
    fun k hk => local_part_fourier_tail μ _ sites D hD
      (fun z u v => path_membership_local_sites steps used colorSteps hUsed i z u v) hUse hChance k hk ht htD d⟩

end

end HarmoniousTrees.CompactDense
