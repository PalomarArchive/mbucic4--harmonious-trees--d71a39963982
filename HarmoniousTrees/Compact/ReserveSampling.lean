module

public import HarmoniousTrees.Compact.ExactPerturbation
public import HarmoniousTrees.Compact.LocalTrials
public import HarmoniousTrees.HallPaigeFanProbability

@[expose] public section

/-! Independent thinning of the reserve preserves a simultaneous supply of pairs. -/

open Finset
open scoped BigOperators symmDiff

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {n : ℕ} [NeZero n]

abbrev ReserveSite (n : ℕ) := Fin 3 × ZMod n

def thinnedParts (A : CyclicParts n) (draw : ReserveSite n → Bool) : CyclicParts n :=
  fun i => (A i).filter (fun x => draw (i,x) = true)

private theorem probability_true_coin (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1/4) :
    (bernoulliLaw q hq hq').probability (fun c => c = true) = q := by
  rw [FiniteLaw.probability_atom]
  simp [bernoulliLaw,bernoulliWeight]

theorem thinned_part_card_tail (A : CyclicParts n) (i : Fin 3)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/4) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (d : ℝ) :
    (FiniteLaw.product (fun _ : ReserveSite n => bernoulliLaw q hq hq')).probability
      (fun x => d ≤ |((thinnedParts A x i).card : ℝ)-(A i).card*q|) ≤
      2*Real.exp (-(t*d)+3*(n : ℝ)*t^2) := by
  classical
  let μ := bernoulliLaw q hq hq'
  let sites (x : ZMod n) : Finset (ReserveSite n) := {(i,x)}
  let event (x : ZMod n) (draw : ReserveSite n → Bool) : Prop := draw (i,x) = true
  have hLocal (x : ZMod n) (_ : x ∈ A i) (a b : ReserveSite n → Bool)
      (h : ∀ y ∈ sites x, a y = b y) : event x a ↔ event x b := by
    simp only [event]
    rw [h (i,x) (mem_singleton_self _)]
  have hUse (y : ReserveSite n) : ((A i).filter (fun x => y ∈ sites x)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx z hz
    exact congrArg Prod.snd ((mem_singleton.mp (mem_filter.mp hx).2).symm.trans
      (mem_singleton.mp (mem_filter.mp hz).2))
  have hP (x : ZMod n) : (FiniteLaw.product (fun _ : ReserveSite n => μ)).probability (event x) = q := by
    have hEq : event x = (fun draw => ∀ y ∈ sites x, draw y = true) := by
      funext draw
      apply propext
      simp [sites,event]
    rw [hEq, product_probability_on_sites (fun _ => μ) (sites x) (fun _ c => c = true)]
    change (∏ _y ∈ ({(i,x)} : Finset (ReserveSite n)), μ.probability (fun c => c = true)) = q
    rw [prod_singleton]
    exact probability_true_coin q hq hq'
  have hSet (draw : ReserveSite n → Bool) :
      successfulTrials (A i) event draw = thinnedParts A draw i := by
    ext x
    simp [event,thinnedParts]
  have hTail := local_trial_count_tail μ (A i) sites event 1 (by decide) hLocal hUse ht (by simpa using ht') d
  dsimp only at hTail
  simp only [hP, hSet, sum_const, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin,
    ZMod.card, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_one] at hTail
  exact hTail

theorem thinned_pair_card_tail (A : CyclicParts n) {j k : Fin 3} (hjk : j ≠ k)
    (a : ZMod n) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/4) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (d : ℝ) :
    (FiniteLaw.product (fun _ : ReserveSite n => bernoulliLaw q hq hq')).probability
      (fun x => d ≤ |((pairsFor (thinnedParts A x) j k a).card : ℝ)-(pairsFor A j k a).card*q^2|) ≤
      2*Real.exp (-(t*d)+3*(n : ℝ)*t^2) := by
  classical
  let μ := bernoulliLaw q hq hq'
  let all := pairsFor A j k a
  let sites (x : ZMod n) : Finset (ReserveSite n) := {(j,x),(k,-a-x)}
  let event (x : ZMod n) (draw : ReserveSite n → Bool) : Prop := ∀ z ∈ sites x, draw z = true
  have hLocal (x : ZMod n) (_ : x ∈ all) (u v : ReserveSite n → Bool)
      (h : ∀ z ∈ sites x, u z = v z) : event x u ↔ event x v := by
    unfold event
    constructor <;> intro hu z hz
    · rw [← h z hz]
      exact hu z hz
    · rw [h z hz]
      exact hu z hz
  have hUse (y : ReserveSite n) : (all.filter (fun x => y ∈ sites x)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx z hz
    have hx' : y = (j,x) ∨ y = (k,-a-x) := by simpa [sites] using (mem_filter.mp hx).2
    have hz' : y = (j,z) ∨ y = (k,-a-z) := by simpa [sites] using (mem_filter.mp hz).2
    rcases hx' with hx' | hx' <;> rcases hz' with hz' | hz'
    · exact congrArg Prod.snd (hx'.symm.trans hz')
    · exact (hjk (congrArg Prod.fst (hx'.symm.trans hz'))).elim
    · exact (hjk (congrArg Prod.fst (hz'.symm.trans hx'))).elim
    · exact sub_right_inj.mp (congrArg Prod.snd (hx'.symm.trans hz'))
  have hP (x : ZMod n) : (FiniteLaw.product (fun _ : ReserveSite n => μ)).probability (event x) = q^2 := by
    change (FiniteLaw.product (fun _ : ReserveSite n => μ)).probability
      (fun draw => ∀ z ∈ sites x, draw z = true) = q^2
    rw [product_probability_on_sites (fun _ => μ) (sites x) (fun _ c => c = true)]
    change (∏ _y ∈ ({(j,x),(k,-a-x)} : Finset (ReserveSite n)), μ.probability (fun c => c = true)) = q^2
    have hne : (j,x) ∉ ({(k,-a-x)} : Finset (ReserveSite n)) :=
      fun he => hjk (congrArg Prod.fst (mem_singleton.mp he))
    have hCoin : μ.probability (fun c => c = true) = q := probability_true_coin q hq hq'
    rw [prod_insert hne, prod_singleton, hCoin, pow_two]
  have hSet (draw : ReserveSite n → Bool) :
      successfulTrials all event draw = pairsFor (thinnedParts A draw) j k a := by
    ext x
    simp only [mem_successfulTrials, all, event, sites, pairsFor, thinnedParts, mem_filter,
      mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    tauto
  have hTail := local_trial_count_tail μ all sites event 1 (by decide) hLocal hUse ht (by simpa using ht') d
  dsimp only at hTail
  simp only [hSet, hP, sum_const, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin,
    ZMod.card, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_one] at hTail
  exact hTail

/-- An independent thinning followed by trimming yields equal-sized reserves.
The loss of pairs caused by trimming is at most the total number of deletions
from the two relevant parts. -/
theorem exists_equal_reserve (A : CyclicParts n) {s h : ℕ} (hCard : ∀ i, (A i).card = s)
    {q t d e : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/4)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hLarge : (h : ℝ)+d ≤ s*q)
    (hSmall : (s : ℝ)*q+d ≤ h+e)
    (hProbability : (3+9*(n : ℝ))*(2*Real.exp (-(t*d)+3*(n : ℝ)*t^2)) < 1) :
    ∃ R : CyclicParts n, (∀ i, R i ⊆ A i) ∧ (∀ i, (R i).card = h) ∧
      ∀ j k : Fin 3, j ≠ k → ∀ a : ZMod n,
        (pairsFor A j k a).card*q^2 - (d+2*e) ≤ ((pairsFor R j k a).card : ℝ) := by
  classical
  let law := FiniteLaw.product (fun _ : ReserveSite n => bernoulliLaw q hq hq')
  let f := 2*Real.exp (-(t*d)+3*(n : ℝ)*t^2)
  let Bad := Fin 3 ⊕ (Fin 3 × Fin 3 × ZMod n)
  let event (i : Bad) (x : ReserveSite n → Bool) : Prop :=
    match i with
    | .inl i => d ≤ |((thinnedParts A x i).card : ℝ)-(A i).card*q|
    | .inr (j,k,a) => j ≠ k ∧
      d ≤ |((pairsFor (thinnedParts A x) j k a).card : ℝ)-(pairsFor A j k a).card*q^2|
  have hEvent (i : Bad) : law.probability (event i) ≤ f := by
    rcases i with i | ⟨j,k,a⟩
    · exact thinned_part_card_tail A i hq hq' ht ht' d
    · by_cases he : j=k
      · subst k
        simp [event, FiniteLaw.probability, f, Real.exp_nonneg]
      · exact (FiniteLaw.probability_mono law (fun x hx => hx.2)).trans
          (thinned_pair_card_tail A he a hq hq' ht ht' d)
  have hProb : law.probability (fun x => ∃ i, event i x) < 1 := by
    apply (FiniteLaw.probability_exists_le_sum law event).trans_lt
    apply (sum_le_sum (fun i (_ : i ∈ univ) => hEvent i)).trans_lt
    simpa [sum_const, nsmul_eq_mul, Bad, Fintype.card_sum, Fintype.card_prod, ZMod.card,
      ← mul_assoc, show (3 : ℝ)*3 = 9 by norm_num, f]
      using hProbability
  have hDraw : ∃ x, ∀ i, ¬event i x := by
    by_contra! h
    have he : (fun x => ∃ i, event i x) = (fun _ => True) := by
      funext x
      exact propext ⟨fun _ => trivial,fun _ => h x⟩
    rw [he, FiniteLaw.probability_true] at hProb
    exact (lt_irrefl 1 hProb)
  obtain ⟨draw,hDraw⟩ := hDraw
  let B := thinnedParts A draw
  have hGood (i : Fin 3) : |((B i).card : ℝ)-s*q| < d := by
    have hh := not_le.mp (hDraw (Sum.inl i))
    simpa only [event,hCard] using hh
  have hEnough (i : Fin 3) : h ≤ (B i).card := by
    have hi := (abs_lt.mp (hGood i)).1
    exact_mod_cast (show (h : ℝ) ≤ (B i).card by linarith)
  choose R hR hRC using fun i => exists_subset_card_eq (hEnough i)
  have hCost (i : Fin 3) : ((B i ∆ R i).card : ℝ) ≤ e := by
    rw [Finset.symmDiff_def, sdiff_eq_empty_iff_subset.mpr (hR i), union_empty, card_sdiff_of_subset (hR i),
      Nat.cast_sub (card_le_card (hR i)), hRC]
    have hi := (abs_lt.mp (hGood i)).2
    linarith
  refine ⟨R, fun i => (hR i).trans (filter_subset _ _), hRC, ?_⟩
  intro j k hjk a
  have hPair : |((pairsFor B j k a).card : ℝ)-(pairsFor A j k a).card*q^2| < d := by
    apply not_le.mp
    exact fun hi => hDraw (Sum.inr (j,k,a)) ⟨hjk,hi⟩
  have hMove := (abs_le.mp (pairsFor_card_change B R j k a)).2
  linarith [(abs_lt.mp hPair).1, hCost j, hCost k]

end

end HarmoniousTrees.CompactDense
