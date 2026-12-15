module

public import HarmoniousTrees.Compact.DenseModels
public import HarmoniousTrees.Compact.ExactRandomStats

@[expose] public section

/-! Exact-model cardinality, Fourier and pair estimates in the leaf case. -/

open Finset
open scoped BigOperators ZMod

namespace HarmoniousTrees.CompactDense

open DenseExact WeightedGreedy

noncomputable section

variable {n : ℕ} [NeZero n]

def leafZeroSumModel (draw : ZMod n → Fin 3) : CyclicParts n := flipThird (leafModel draw)

def leafSite (i : Fin 3) (x : ZMod n) := if i=2 then -x else x

def leafChannel (i : Fin 3) : Fin 3 := if i=0 then 1 else 2

theorem mem_leaf_zero_sum (draw : ZMod n → Fin 3) (i : Fin 3) (x : ZMod n) :
    x ∈ leafZeroSumModel draw i ↔ draw (leafSite i x) = leafChannel i := by
  fin_cases i <;>
    simp [leafZeroSumModel,leafModel,flipThird,leafSite,leafChannel,sampledSet,mem_negateSet]

theorem leaf_membership_probability {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4) (i : Fin 3) (x : ZMod n) :
    (FiniteLaw.product (fun _ : ZMod n => exteriorLaw p hp hp')).probability
      (fun draw => x ∈ leafZeroSumModel draw i) = p := by
  let μ := exteriorLaw p hp hp'
  let S : Finset (ZMod n) := {leafSite i x}
  have hEvent : (fun draw => x ∈ leafZeroSumModel draw i) =
      (fun draw : ZMod n → Fin 3 => ∀ z ∈ S, draw z = leafChannel i) := by
    funext draw
    exact propext (by simp [mem_leaf_zero_sum,S])
  rw [hEvent, product_probability_on_sites (fun _ => μ) S (fun _ c => c = leafChannel i)]
  change (∏ _z ∈ ({leafSite i x} : Finset (ZMod n)), μ.probability (fun c => c = leafChannel i)) = p
  rw [prod_singleton, FiniteLaw.probability_atom]
  have hi : leafChannel i ≠ 0 := by unfold leafChannel; split <;> decide
  simp [μ,exteriorLaw,exteriorWeight,hi]

private theorem leaf_site_is_injective (i : Fin 3) : Function.Injective (leafSite (n := n) i) := by
  intro a b h
  by_cases hi : i=2
  · exact neg_injective (by simpa only [leafSite,ite_eq_left hi] using h)
  · simpa only [leafSite,ite_eq_right hi] using h

theorem leaf_card_and_fourier_tails {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4) (i : Fin 3)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (d : ℝ) :
    let law := FiniteLaw.product (fun _ : ZMod n => exteriorLaw p hp hp')
    (law.probability (fun draw => d ≤ |((leafZeroSumModel draw i).card : ℝ)-n*p|) ≤
      2*Real.exp (-(t*d)+(n : ℝ)*t^2)) ∧
    (∀ k : ZMod n, k ≠ 0 → law.probability
      (fun draw => 2*d ≤ ‖𝓕 (fun x => (indicator (leafZeroSumModel draw i) x : ℂ)) k‖) ≤
      4*Real.exp (-(t*d)+(n : ℝ)*t^2)) := by
  let μ := exteriorLaw p hp hp'
  let sites (x : ZMod n) : Finset (ZMod n) := {leafSite i x}
  have hLocal (z : ZMod n) (x y : ZMod n → Fin 3) (h : ∀ s ∈ sites z, x s = y s) :
      z ∈ leafZeroSumModel x i ↔ z ∈ leafZeroSumModel y i := by
    rw [mem_leaf_zero_sum,mem_leaf_zero_sum,h (leafSite i z) (mem_singleton_self _)]
  have hUse (s : ZMod n) : ((univ : Finset (ZMod n)).filter (fun x => s ∈ sites x)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact leaf_site_is_injective i ((mem_singleton.mp (mem_filter.mp hx).2).symm.trans
      (mem_singleton.mp (mem_filter.mp hy).2))
  refine ⟨?_,?_⟩
  · simpa only [Nat.cast_one,mul_one] using (local_part_card_tail μ (fun draw => leafZeroSumModel draw i)
      sites 1 (by decide) hLocal hUse (leaf_membership_probability hp hp' i) ht (by simpa using ht') d)
  · intro k hk
    simpa only [Nat.cast_one,mul_one] using (local_part_fourier_tail μ (fun draw => leafZeroSumModel draw i)
      sites 1 (by decide) hLocal hUse (leaf_membership_probability hp hp' i) k hk ht (by simpa using ht') d)

theorem leaf_pair_exception_count {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a : ZMod n) (ha : a ≠ 0 ∨ i = 2) :
    ((univ : Finset (ZMod n)).filter (fun x => leafSite j x=leafSite k (-a-x))).card ≤ 2 := by
  have hTwo : ((univ : Finset (ZMod n)).filter (fun x => x = -a-x)).card ≤ 2 := by
    have hEq : ((univ : Finset (ZMod n)).filter (fun x => x = -a-x)) =
        univ.filter (fun x => (2 : ZMod n)*x + 0 = -a) := by
      ext z
      simp only [mem_filter,mem_univ,true_and]
      constructor <;> intro h <;> linear_combination h
    rw [hEq]
    exact nat_affine_fibre_card_le (by decide : 0 < (2 : ℕ)) 0 (-a)
  by_cases hj : j=2
  · have hk : k ≠ 2 := fun he => hjk (hj.trans he.symm)
    have hi : i ≠ 2 := fun he => hij (he.trans hj.symm)
    have ha' := ha.resolve_right hi
    simp [leafSite,hj,hk,sub_eq_add_neg,ha']
  · by_cases hk : k=2
    · have hi : i ≠ 2 := fun he => hik (he.trans hk.symm)
      have ha' := ha.resolve_right hi
      simp [leafSite,hj,hk,sub_eq_add_neg,ha']
    · simpa only [leafSite,ite_eq_right hj,ite_eq_right hk] using hTwo

theorem leaf_pairs_tail {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a : ZMod n) (ha : a ≠ 0 ∨ i = 2)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t*2 ≤ 1) (d : ℝ) :
    (FiniteLaw.product (fun _ : ZMod n => exteriorLaw p hp hp')).probability
      (fun draw => d+2 ≤ |((pairsFor (leafZeroSumModel draw) j k a).card : ℝ)-n*p^2|) ≤
      2*Real.exp (-(t*d)+(n : ℝ)*(t*2)^2) := by
  classical
  let μ := exteriorLaw p hp hp'
  let law := FiniteLaw.product (fun _ : ZMod n => μ)
  let exceptional := (univ : Finset (ZMod n)).filter (fun x => leafSite j x=leafSite k (-a-x))
  let event (x : ZMod n) (draw : ZMod n → Fin 3) : Prop :=
    x ∈ leafZeroSumModel draw j ∧ -a-x ∈ leafZeroSumModel draw k
  let sites (x : ZMod n) : Finset (ZMod n) := {leafSite j x,leafSite k (-a-x)}
  have hLocal (z : ZMod n) (x y : ZMod n → Fin 3) (h : ∀ s ∈ sites z, x s = y s) : event z x ↔ event z y := by
    change z ∈ leafZeroSumModel x j ∧ -a-z ∈ leafZeroSumModel x k ↔
      z ∈ leafZeroSumModel y j ∧ -a-z ∈ leafZeroSumModel y k
    simp only [mem_leaf_zero_sum,h _ (mem_insert_self _ _),h _ (mem_insert_of_mem (mem_singleton_self _))]
  have hUse (s : ZMod n) : ((univ : Finset (ZMod n)).filter (fun x => s ∈ sites x)).card ≤ 2 := by
    let L := (univ : Finset (ZMod n)).filter (fun x => s = leafSite j x)
    let R := (univ : Finset (ZMod n)).filter (fun x => s = leafSite k (-a-x))
    have hL : L.card ≤ 1 := card_le_one.mpr (fun x hx y hy =>
      leaf_site_is_injective j ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2))
    have hR : R.card ≤ 1 := card_le_one.mpr (fun x hx y hy =>
      sub_right_inj.mp (leaf_site_is_injective k ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)))
    rw [show ((univ : Finset (ZMod n)).filter (fun x => s ∈ sites x)) = L ∪ R by
      ext x; simp [sites,L,R]]
    exact (card_union_le _ _).trans (Nat.add_le_add hL hR)
  have hP (x : ZMod n) (hx : x ∉ exceptional) : law.probability (event x) = p^2 := by
    have hx' : leafSite j x ≠ leafSite k (-a-x) := fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    have hDisj : Disjoint ({leafSite j x} : Finset (ZMod n)) {leafSite k (-a-x)} := by
      simpa using hx'
    have hLocalJ (u v : ZMod n → Fin 3) (h : ∀ s ∈ ({leafSite j x} : Finset (ZMod n)), u s = v s) :
        x ∈ leafZeroSumModel u j ↔ x ∈ leafZeroSumModel v j := by
      simp only [mem_leaf_zero_sum,h _ (mem_singleton_self _)]
    have hLocalK (u v : ZMod n → Fin 3) (h : ∀ s ∈ ({leafSite k (-a-x)} : Finset (ZMod n)), u s = v s) :
        -a-x ∈ leafZeroSumModel u k ↔ -a-x ∈ leafZeroSumModel v k := by
      simp only [mem_leaf_zero_sum,h _ (mem_singleton_self _)]
    rw [show law.probability (event x) = _ from independent_of_disjoint_sites μ _ _ hDisj _ _ hLocalJ hLocalK,
      leaf_membership_probability hp hp' j, leaf_membership_probability hp hp' k, pow_two]
  have hTail := pair_count_tail_with_exceptions μ event sites exceptional 2 (by decide) hLocal hUse
    (sq_nonneg p) (by nlinarith : p^2 ≤ 1) hP ht (by simpa using ht') d
  have hSuccess (draw : ZMod n → Fin 3) :
      successfulTrials univ event draw = pairsFor (leafZeroSumModel draw) j k a := by
    ext x
    simp [event,pairsFor]
  have hExc : (exceptional.card : ℝ) ≤ 2 := by exact_mod_cast leaf_pair_exception_count hij hik hjk a ha
  exact (FiniteLaw.probability_mono law (fun draw h => by
    rw [hSuccess]
    exact (add_le_add le_rfl hExc).trans h)).trans hTail

end

end HarmoniousTrees.CompactDense
