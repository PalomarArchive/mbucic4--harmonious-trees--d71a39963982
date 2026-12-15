module

public import HarmoniousTrees.Compact.CatalogueTail
public import HarmoniousTrees.Compact.AffineCatalogue
public import HarmoniousTrees.Compact.LeafStatistics

@[expose] public section

/-! Sample the single steeper affine request used to set the missing color in the leaf case. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {n K : ℕ} [NeZero n]

abbrev HeldLeafMenu (n K : ℕ) := ZMod n × ZMod n × ZMod n × Fin K

def heldLeafSlope (M : HeldLeafMenu n K) (j : Fin 4) : ℤ :=
  ![1,1,1,-((M.2.2.2.val : ℤ)+1)] j

def heldLeafOffset (M : HeldLeafMenu n K) (j : Fin 4) : ZMod n :=
  ![0,M.1,M.2.1,M.2.2.1] j

def heldLeafSites (M : HeldLeafMenu n K) (x : ZMod n) : Finset (ZMod n) :=
  affineSites (univ : Finset (Fin 4)) (heldLeafSlope M) (heldLeafOffset M) (fun _ => {0}) x

def heldLeafEvent (M : HeldLeafMenu n K) (x : ZMod n) (draw : ZMod n → Fin 3) : Prop :=
  ∀ a ∈ heldLeafSites M x, draw a=2

def HeldLeafSuccess (p : ℝ) (draw : ZMod n → Fin 3) : Prop :=
  CatalogueSuccess (univ : Finset (HeldLeafMenu n K)) (fun _ => (univ : Finset (ZMod n)))
    heldLeafEvent (p^4) draw

private theorem held_leaf_slope_ne (M : HeldLeafMenu n K) (j : Fin 4) : heldLeafSlope M j ≠ 0 := by
  fin_cases j <;> norm_num [heldLeafSlope] <;> omega

private theorem held_leaf_slope_budget (M : HeldLeafMenu n K) :
    (∑ j : Fin 4, (heldLeafSlope M j).natAbs) ≤ 3+K := by
  rw [Fin.sum_univ_four]
  have h := M.2.2.2.isLt
  change (1 : ℤ).natAbs+(1 : ℤ).natAbs+(1 : ℤ).natAbs+(-((M.2.2.2.val : ℤ)+1)).natAbs ≤ 3+K
  have hNat : (-((M.2.2.2.val : ℤ)+1)).natAbs = M.2.2.2.val+1 := by
    rw [Int.natAbs_neg]
    omega
  rw [hNat]
  norm_num

theorem held_leaf_event_probability (M : HeldLeafMenu n K) (x : ZMod n) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1/4) :
    p^4 ≤ (FiniteLaw.product (fun _ : ZMod n => exteriorLaw p hp hp')).probability (heldLeafEvent M x) := by
  let μ := exteriorLaw p hp hp'
  have hSites : (heldLeafSites M x).card ≤ 4 := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _j : Fin 4, (1 : ℕ) := sum_le_sum (fun j _ =>
        (card_image_le (s := ({0} : Finset (ZMod n)))).trans_eq (card_singleton _))
      _ = _ := by simp
  change p^4 ≤ (FiniteLaw.product (fun _ : ZMod n => μ)).probability
    (fun draw => ∀ a ∈ heldLeafSites M x, draw a=2)
  rw [product_probability_on_sites (fun _ : ZMod n => μ) (heldLeafSites M x) (fun _ c => c=2)]
  simp_rw [FiniteLaw.probability_atom]
  have hAtom : μ.weight 2 = p := by simp [μ,exteriorLaw,exteriorWeight]
  rw [hAtom,prod_const]
  exact pow_le_pow_of_le_one hp (by linarith) hSites

theorem held_leaf_catalogue_failure {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4) :
    (FiniteLaw.product (fun _ : ZMod n => exteriorLaw p hp hp')).probability
      (fun draw => ¬HeldLeafSuccess (K := K) p draw) ≤
      ((n : ℝ)^3*K)*(2*Real.exp (-((n : ℝ)*(p^4)^2/(16*(3+K)^2)))) := by
  let μ := exteriorLaw p hp hp'
  have hN : 0 < Fintype.card (ZMod n) := by rw [ZMod.card]; exact NeZero.pos n
  have hTail := catalogue_failure_le_sum (G := ZMod n) (C := Fin 3)
    μ (univ : Finset (HeldLeafMenu n K)) (fun _ => univ) heldLeafSites heldLeafEvent (3+K)
    (by omega) (fun M _ x _ u v h => by
      constructor
      · exact fun hu a ha => (h a ha).symm.trans (hu a ha)
      · exact fun hv a ha => (h a ha).trans (hv a ha))
    (fun M _ a => (count_affine_site_uses (univ : Finset (Fin 4))
      (heldLeafSlope M) (heldLeafOffset M) (fun _ => {0}) (fun j _ => held_leaf_slope_ne M j) univ a).trans
      (by simpa only [card_singleton,one_mul] using held_leaf_slope_budget M))
    (show 0 ≤ p^4 by positivity) (pow_le_one₀ hp (by linarith))
    (fun M _ x _ => held_leaf_event_probability M x hp hp') hN
  refine hTail.trans_eq ?_
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hCard : (Fintype.card (HeldLeafMenu n K) : ℝ) = (n : ℝ)^3*K := by
    simp only [HeldLeafMenu,Fintype.card_prod,Fintype.card_fin,ZMod.card,Nat.cast_mul]
    ring
  simp only [card_univ,ZMod.card,sum_const,nsmul_eq_mul,hCard,Nat.cast_add,Nat.cast_ofNat]
  congr 4
  field_simp <;> ring

end

end HarmoniousTrees.CompactDense
