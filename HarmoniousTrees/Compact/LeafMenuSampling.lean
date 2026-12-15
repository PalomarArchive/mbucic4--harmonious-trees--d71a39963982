module

public import HarmoniousTrees.Compact.LeafCertificates
public import HarmoniousTrees.Compact.LeafCatalogue
public import HarmoniousTrees.Compact.SignedMenuProbability

@[expose] public section

/-! Choose a single leaf sample that satisfies the matching statistics and every signed menu. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {n : ℕ} [NeZero n]

def leafMenuShifts (_ _ : Fin 3) : Finset (ZMod n) := {0}

def leafMenuEvent (M : SignedMenu n) (x : ZMod n) (draw : ZMod n → Fin 3) : Prop :=
  ∀ j ∈ signedMenuActive M, draw (signedMenuValue M j x) = leafChannel (signedMenuPart M j)

def LeafMenuSuccess (p : ℝ) (draw : ZMod n → Fin 3) : Prop :=
  CatalogueSuccess (signedMenuCatalogue leafMenuShifts) (fun M => signedMenuTrials M leafMenuShifts)
    leafMenuEvent (p^10) draw

theorem leaf_menu_failure_bound {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4) (hN : 400 ≤ n) :
    (FiniteLaw.product (fun _ : ZMod n => exteriorLaw p hp hp')).probability
      (fun draw => ¬LeafMenuSuccess p draw) ≤
        (1+6*(n : ℝ))^10*(2*Real.exp (-((n : ℝ)*(p^10)^2/(64*10^2)))) := by
  let sites (M : SignedMenu n) := affineSites (signedMenuActive M) (signedMenuSlope M)
    (signedMenuOffset M) (fun _ => {0})
  have hSize (M : SignedMenu n) : (signedMenuActive M).card ≤ 10 :=
    (card_le_card (subset_univ _)).trans_eq (by simp)
  have hSlope (M : SignedMenu n) (j : Fin 10) : signedMenuSlope M j ≠ 0 := by
    unfold signedMenuSlope
    split <;> decide
  apply signed_menu_failure_bound (exteriorLaw p hp hp') leafMenuShifts 1
      (fun _ _ => (card_singleton _).le) (by simpa using hN) sites leafMenuEvent 10 (by decide)
  · intro M _ x _ u v h
    have hEq (j : Fin 10) (hj : j ∈ signedMenuActive M) : u (signedMenuValue M j x) = v (signedMenuValue M j x) := by
      apply h
      exact mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨0,mem_singleton_self _,by simp [signedMenuValue]⟩⟩
    exact ⟨fun hu j hj => (hEq j hj).symm.trans (hu j hj),fun hv j hj => (hEq j hj).trans (hv j hj)⟩
  · intro M _ s
    refine (count_affine_site_uses (signedMenuActive M) (signedMenuSlope M) (signedMenuOffset M)
      (fun _ => {0}) (fun j _ => hSlope M j) _ s).trans ?_
    simp only [card_singleton,signedMenuSlope_natAbs,one_mul,sum_const]
    change (signedMenuActive M).card*1 ≤ 10
    rw [Nat.mul_one]
    exact hSize M
  · positivity
  · exact pow_le_one₀ hp (by linarith)
  · intro M _ x hx
    have hDistinct := signed_menu_trial_injective M leafMenuShifts (fun _ _ => mem_singleton_self _) hx
    have hOnce := leaf_joint_request_probability (signedMenuActive M) (fun j => signedMenuValue M j x)
      (fun j => leafChannel (signedMenuPart M j)) hDistinct (fun j _ => by unfold leafChannel; split <;> decide) hp hp'
    unfold leafMenuEvent
    rw [hOnce]
    exact pow_le_pow_of_le_one hp (by linarith) (hSize M)

theorem exists_leaf_statistics_and_signed_menus {p t d : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4)
    (ht : 0 ≤ t) (ht' : t*2 ≤ 1) (hN : 400 ≤ n)
    (hBound : (3+30*(n : ℝ))*(4*Real.exp (-(t*d)+(n : ℝ)*(t*2)^2)) +
      (1+6*(n : ℝ))^10*(2*Real.exp (-((n : ℝ)*(p^10)^2/(64*10^2)))) < 1) :
    ∃ draw : ZMod n → Fin 3, LeafStatisticsGood p d draw ∧ LeafMenuSuccess p draw :=
  exists_leaf_raw_statistics_and hp hp' ht ht' (LeafMenuSuccess p)
    ((add_le_add le_rfl (leaf_menu_failure_bound hp hp' hN)).trans_lt hBound)

theorem exists_leaf_statistics_menus_and {p t d : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4)
    (ht : 0 ≤ t) (ht' : t*2 ≤ 1) (hN : 400 ≤ n)
    (extra : (ZMod n → Fin 3) → Prop) (e : ℝ)
    (hExtra : (FiniteLaw.product (fun _ : ZMod n => exteriorLaw p hp hp')).probability
      (fun draw => ¬extra draw) ≤ e)
    (hBound : (3+30*(n : ℝ))*(4*Real.exp (-(t*d)+(n : ℝ)*(t*2)^2)) +
      (1+6*(n : ℝ))^10*(2*Real.exp (-((n : ℝ)*(p^10)^2/(64*10^2))))+e < 1) :
    ∃ draw : ZMod n → Fin 3, LeafStatisticsGood p d draw ∧ LeafMenuSuccess p draw ∧ extra draw := by
  let law := FiniteLaw.product (fun _ : ZMod n => exteriorLaw p hp hp')
  have hUnion : law.probability (fun draw => ¬(LeafMenuSuccess p draw ∧ extra draw)) ≤
      (1+6*(n : ℝ))^10*(2*Real.exp (-((n : ℝ)*(p^10)^2/(64*10^2))))+e := by
    rw [show (fun draw => ¬(LeafMenuSuccess p draw ∧ extra draw)) =
      (fun draw => ¬LeafMenuSuccess p draw ∨ ¬extra draw) from
        funext (fun _ => propext (by tauto))]
    exact (FiniteLaw.probability_or_le law _ _).trans (add_le_add (leaf_menu_failure_bound hp hp' hN) hExtra)
  exact exists_leaf_raw_statistics_and hp hp' ht ht' (fun draw => LeafMenuSuccess p draw ∧ extra draw)
    ((add_le_add le_rfl hUnion).trans_lt (by simpa only [add_assoc] using hBound))

end

end HarmoniousTrees.CompactDense
