module

public import HarmoniousTrees.Compact.DenseStageLoss

@[expose] public section

/-! Trim the two types of label demands, then trim their total to the colour supply. -/

open Finset Filter
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {J : Type*} [Fintype J]

def taggedDemand (tag : J → Bool) (d : J → ℕ) (b : Bool) (j : J) : ℕ :=
  if tag j = b then d j else 0

theorem tagged_sum (tag : J → Bool) (d : J → ℕ) :
    (∑ j, taggedDemand tag d true j) + (∑ j, taggedDemand tag d false j) = ∑ j, d j := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  cases h : tag j <;> simp [taggedDemand,h]

theorem trim_demand (d : J → ℕ) (k : ℕ) :
    ∃ q : J → ℕ, (∀ j, q j ≤ d j) ∧ ∑ j, q j = min k (∑ j, d j) := by
  suffices ∀ (S : Finset J) (a : ℕ), a ≤ ∑ j ∈ S, d j →
      ∃ q : J → ℕ, (∀ j, q j ≤ d j) ∧ ∑ j ∈ S, q j = a by
    exact this _ _ (min_le_right _ _)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro a ha
    exact ⟨fun _ => 0,fun _ => Nat.zero_le _,by simp_all⟩
  | @insert i S hi ih =>
    intro a ha
    rw [sum_insert hi] at ha
    obtain ⟨q,hq,hs⟩ := ih (a-d i) (by omega)
    refine ⟨fun j => if j = i then min (d i) a else q j,?_,?_⟩
    · intro j
      dsimp only
      split
      · subst j
        exact min_le_left _ _
      · exact hq _
    · rw [sum_insert hi,ite_eq_left rfl]
      have he : ∑ j ∈ S, (if j = i then min (d i) a else q j) = ∑ j ∈ S, q j :=
        sum_congr rfl (fun j hj => ite_eq_right (fun h : j = i => hi (h ▸ hj)))
      rw [he,hs]
      omega

theorem trim_three_pools (tag : J → Bool) (d : J → ℕ) (x v u : ℕ) :
    ∃ q : J → ℕ, (∀ j, q j ≤ d j) ∧
      (∑ j, taggedDemand tag q true j) ≤ x ∧ (∑ j, taggedDemand tag q false j) ≤ v ∧
      (∑ j, q j) ≤ u ∧
      (∑ j, d j) ≤ (∑ j, q j) + ((∑ j, taggedDemand tag d true j) - x) +
        ((∑ j, taggedDemand tag d false j) - v) + ((∑ j, d j) - u) := by
  obtain ⟨a,ha,hs⟩ := trim_demand (taggedDemand tag d true) x
  obtain ⟨b,hb,ht⟩ := trim_demand (taggedDemand tag d false) v
  obtain ⟨q,hq,hSum⟩ := trim_demand (fun j => a j+b j) u
  rw [sum_add_distrib] at hSum
  have hp (j) : q j ≤ d j ∧ taggedDemand tag q true j ≤ a j ∧ taggedDemand tag q false j ≤ b j := by
    have h₁ := ha j
    have h₂ := hb j
    have h₃ := hq j
    cases he : tag j <;> simp [taggedDemand,he] at h₁ h₂ ⊢ <;> omega
  refine ⟨q,fun j => (hp j).1,?_,?_,?_,?_⟩
  · exact (sum_le_sum (fun j _ => (hp j).2.1)).trans (hs.trans_le (min_le_left _ _))
  · exact (sum_le_sum (fun j _ => (hp j).2.2)).trans (ht.trans_le (min_le_left _ _))
  · exact hSum.trans_le (min_le_left _ _)
  · have := tagged_sum tag d
    omega

end

end HarmoniousTrees.CompactDense
