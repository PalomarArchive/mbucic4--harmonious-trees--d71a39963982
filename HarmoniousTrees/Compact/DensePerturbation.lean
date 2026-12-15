module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.SymmDiff
public import Mathlib.Tactic

@[expose] public section

/-! Bound final symmetric differences by the assignments outside a sampled set. -/

open Finset
open scoped Classical symmDiff

namespace HarmoniousTrees.CompactDense

variable {A : Type*} [DecidableEq A]

theorem set_difference_count_to_symmDiff (sample actual : Finset A) {m : ℕ} {B e : ℝ}
    (hSize : actual.card=m) (hSample : |(sample.card : ℝ)-m| ≤ e)
    (hChanges : ((actual \ sample).card : ℝ) ≤ B) : ((sample ∆ actual).card : ℝ) ≤ 2*B+e := by
  have h₁ := card_sdiff_add_card_inter sample actual
  have h₂ := card_sdiff_add_card_inter actual sample
  rw [inter_comm actual sample] at h₂
  have hA : (((sample \ actual).card : ℝ)+(sample ∩ actual).card) = sample.card := by exact_mod_cast h₁
  have hB : (((actual \ sample).card : ℝ)+(sample ∩ actual).card) = m := by rw [← hSize]; exact_mod_cast h₂
  have hCard : (sample ∆ actual).card = (sample \ actual).card+(actual \ sample).card := by
    rw [symmDiff_def,card_union_of_disjoint]
    exact disjoint_left.mpr (fun x ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1)
  rw [hCard,Nat.cast_add]
  linarith [(abs_le.mp hSample).2]

theorem sampled_sites_consumed_to_symmDiff (sample actual : Finset A) {m : ℕ} {B e : ℝ}
    (hSize : actual.card=m) (hSample : |(sample.card : ℝ)-m| ≤ e)
    (hConsumed : ((sample \ actual).card : ℝ) ≤ B) : ((sample ∆ actual).card : ℝ) ≤ 2*B+e := by
  have h₁ := card_sdiff_add_card_inter sample actual
  have h₂ := card_sdiff_add_card_inter actual sample
  rw [inter_comm actual sample] at h₂
  have hA : (((sample \ actual).card : ℝ)+(sample ∩ actual).card) = sample.card := by exact_mod_cast h₁
  have hB : (((actual \ sample).card : ℝ)+(sample ∩ actual).card) = m := by rw [← hSize]; exact_mod_cast h₂
  have hCard : (sample ∆ actual).card = (sample \ actual).card+(actual \ sample).card := by
    rw [symmDiff_def,card_union_of_disjoint]
    exact disjoint_left.mpr (fun x ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1)
  rw [hCard,Nat.cast_add]
  linarith [(abs_le.mp hSample).1]

theorem card_symmDiff_le_add (L M R : Finset A) :
    (L ∆ R).card ≤ (L ∆ M).card+(M ∆ R).card :=
  (card_le_card (symmDiff_triangle L M R)).trans (card_union_le _ _)

end HarmoniousTrees.CompactDense
