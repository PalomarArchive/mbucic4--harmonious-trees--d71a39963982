module

public import HarmoniousTrees.Compact.CyclicFibres

@[expose] public section

/-! Fibre counts for locality neighborhoods translated to a pair of sites. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

variable {n : ℕ} [NeZero n]

noncomputable section

def shiftedSites (offsets : Finset (ZMod n)) (x : ZMod n) : Finset (ZMod n) :=
  offsets.image (x + ·)

theorem count_shifted_site_uses (offsets : Finset (ZMod n)) (sites : Finset (ZMod n))
    (y : ZMod n) :
    (sites.filter (fun x => y ∈ shiftedSites offsets x)).card ≤ offsets.card := by
  have hSub : sites.filter (fun x => y ∈ shiftedSites offsets x) ⊆ offsets.image (fun d => y-d) := by
    intro x hx
    obtain ⟨d,hd,hEq⟩ := mem_image.mp (mem_filter.mp hx).2
    exact mem_image.mpr ⟨d,hd,by rw [← hEq, add_sub_cancel_right]⟩
  exact (card_le_card hSub).trans card_image_le

theorem count_reflected_shifted_site_uses (offsets : Finset (ZMod n)) (sites : Finset (ZMod n))
    (a y : ZMod n) :
    (sites.filter (fun x => y ∈ shiftedSites offsets (-a-x))).card ≤ offsets.card := by
  have hSub : sites.filter (fun x => y ∈ shiftedSites offsets (-a-x)) ⊆
      offsets.image (fun d => -a+d-y) := by
    intro x hx
    obtain ⟨d,hd,hEq⟩ := mem_image.mp (mem_filter.mp hx).2
    exact mem_image.mpr ⟨d,hd,by rw [← hEq]; abel⟩
  exact (card_le_card hSub).trans card_image_le

theorem count_pair_site_uses (L R : Finset (ZMod n)) (sites : Finset (ZMod n)) (a y : ZMod n) :
    (sites.filter (fun x => y ∈ shiftedSites L x ∪ shiftedSites R (-a-x))).card ≤ L.card+R.card := by
  rw [show (sites.filter (fun x => y ∈ shiftedSites L x ∪ shiftedSites R (-a-x))) =
      sites.filter (fun x => y ∈ shiftedSites L x) ∪ sites.filter (fun x => y ∈ shiftedSites R (-a-x)) by
    ext x
    simp only [mem_filter,mem_union]
    tauto]
  exact (card_union_le _ _).trans (Nat.add_le_add (count_shifted_site_uses L sites y)
    (count_reflected_shifted_site_uses R sites a y))

def overlappingPairSites (L R : Finset (ZMod n)) (a : ZMod n) : Finset (ZMod n) := by
  classical
  exact univ.filter (fun x => ¬Disjoint (shiftedSites L x) (shiftedSites R (-a-x)))

theorem count_overlapping_pair_sites (L R : Finset (ZMod n)) (a : ZMod n) :
    (overlappingPairSites L R a).card ≤ 2*L.card*R.card := by
  classical
  let fibres (p : ZMod n × ZMod n) := (univ : Finset (ZMod n)).filter (fun x =>
    (2 : ZMod n)*x+(a+p.1-p.2)=0)
  have hSub : overlappingPairSites L R a ⊆ (L ×ˢ R).biUnion fibres := by
    intro x hx
    have hh : ¬Disjoint (shiftedSites L x) (shiftedSites R (-a-x)) := (mem_filter.mp hx).2
    rw [disjoint_left] at hh
    push_neg at hh
    obtain ⟨y,hy,hy'⟩ := hh
    obtain ⟨d,hd,hXd⟩ := mem_image.mp hy
    obtain ⟨e,he,hXe⟩ := mem_image.mp hy'
    refine mem_biUnion.mpr ⟨(d,e),mem_product.mpr ⟨hd,he⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    change (2 : ZMod n)*x+(a+d-e)=0
    linear_combination hXd-hXe
  apply (card_le_card hSub).trans (card_biUnion_le.trans _)
  have hFibre (p : ZMod n × ZMod n) : (fibres p).card ≤ 2 :=
    nat_affine_fibre_card_le (by decide : 0 < (2 : ℕ)) (a+p.1-p.2) 0
  simpa [sum_const,nsmul_eq_mul,card_product,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using
    sum_le_sum (fun p (_ : p ∈ L ×ˢ R) => hFibre p)

end

end HarmoniousTrees.CompactDense
