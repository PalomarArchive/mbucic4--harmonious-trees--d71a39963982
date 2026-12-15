module

public import HarmoniousTrees.Compact.PathCertificates
public import HarmoniousTrees.Compact.PathMenuCompatibility
public import HarmoniousTrees.Compact.SignedMenuProbability

@[expose] public section

/-! Choose a single path sample with the matching statistics and every signed menu. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {n : ℕ} [NeZero n]

def pathMenuProbability (p : ℝ) : ℝ := (3/4)^160*(p/3)^10

def pathMenuEvent (steps used colorSteps : Finset (ZMod n)) (M : SignedMenu n)
    (x : ZMod n) (draw : ZMod n → PathCoin) : Prop :=
  ∀ j ∈ signedMenuActive M, signedMenuValue M j x ∈
    pathRequestedParts steps used colorSteps draw (signedMenuPart M j)

def PathMenuSuccess (steps used colorSteps : Finset (ZMod n)) (p : ℝ) (draw : ZMod n → PathCoin) : Prop :=
  CatalogueSuccess (signedMenuCatalogue (pathMenuShifts steps colorSteps))
    (fun M => signedMenuTrials M (pathMenuShifts steps colorSteps))
    (pathMenuEvent steps used colorSteps) (pathMenuProbability p) draw

theorem path_menu_failure_bound (steps used colorSteps : Finset (ZMod n)) (hZero : 0 ∈ steps)
    (hUsed : used ⊆ steps) (hSteps : steps.card ≤ 4) (hColors : colorSteps.card ≤ 2) (hN : 6800 ≤ n)
    {p qx qy qz : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4)
    (hx : 0 ≤ qx) (hy : 0 ≤ qy) (hz : 0 ≤ qz) (hx' : qx ≤ 1/4) (hy' : qy ≤ 1/4) (hz' : qz ≤ 1/4)
    (hqx : p/3 ≤ qx) (hqy : p ≤ qy) (hqz : p ≤ qz) :
    (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
      (fun draw => ¬PathMenuSuccess steps used colorSteps p draw) ≤
        (1+6*(n : ℝ))^10*(2*Real.exp (-((n : ℝ)*(pathMenuProbability p)^2/(64*730^2)))) := by
  let μ := pathCoinLaw qx qy qz hx hy hz hx' hy' hz'
  let law := FiniteLaw.product (fun _ : ZMod n => μ)
  let shift := pathMenuShifts steps colorSteps
  let O := pathFootprintOffsets steps colorSteps
  let sites (M : SignedMenu n) := affineSites (signedMenuActive M) (signedMenuSlope M)
    (signedMenuOffset M) (fun _ => O)
  have hSize (M : SignedMenu n) : (signedMenuActive M).card ≤ 10 :=
    (card_le_card (subset_univ _)).trans_eq (by simp)
  have hSlope (M : SignedMenu n) (j : Fin 10) : signedMenuSlope M j ≠ 0 := by
    unfold signedMenuSlope
    split <;> decide
  apply signed_menu_failure_bound μ shift 17 (path_menu_shifts_card steps colorSteps hSteps hColors)
      hN sites (pathMenuEvent steps used colorSteps) 730 (by decide)
  · intro M _ x _ u v h
    have hEq (j : Fin 10) (hj : j ∈ signedMenuActive M) :
        signedMenuValue M j x ∈ pathRequestedParts steps used colorSteps u (signedMenuPart M j) ↔
        signedMenuValue M j x ∈ pathRequestedParts steps used colorSteps v (signedMenuPart M j) :=
      path_requested_membership_local steps used colorSteps hZero hUsed _ _ u v
        (fun a ha => h _ (mem_biUnion.mpr ⟨j,hj,mem_image_of_mem _ ha⟩))
    exact ⟨fun hu j hj => (hEq j hj).mp (hu j hj),fun hv j hj => (hEq j hj).mpr (hv j hj)⟩
  · intro M _ s
    refine (count_affine_site_uses (signedMenuActive M) (signedMenuSlope M) (signedMenuOffset M)
      (fun _ => O) (fun j _ => hSlope M j) _ s).trans ?_
    simp only [signedMenuSlope_natAbs,mul_one,sum_const]
    change (signedMenuActive M).card*O.card ≤ 730
    exact (Nat.mul_le_mul (hSize M) (path_footprint_offsets_card_le steps colorSteps hSteps hColors)).trans_eq (by decide)
  · unfold pathMenuProbability
    positivity
  · exact mul_le_one₀ (pow_le_one₀ (by norm_num) (by norm_num))
      (by positivity) (pow_le_one₀ (by positivity) (by linarith))
  · intro M _ x hxT
    let S := pathAffineSites (signedMenuActive M) (signedMenuSlope M) (signedMenuOffset M) (signedMenuPart M) x
    obtain ⟨hCount,hX,hZ⟩ := path_menu_affine_sites_compatible steps colorSteps M x hxT
    refine (path_request_chance_lower steps used colorSteps (S 0) (S 1) (S 2) hSteps hColors hCount hX hZ
      hp hp' hx hy hz hx' hy' hz' hqx (by linarith) (by linarith)).trans (law.probability_mono ?_)
    intro draw ⟨h0,h1,h2⟩ j hj
    have hPart (l : Fin 3) (hl : signedMenuPart M j=l) : signedMenuValue M j x ∈ S l :=
      mem_image_of_mem _ (mem_filter.mpr ⟨hj,hl⟩)
    have hAt (l : Fin 3) (hl : signedMenuPart M j=l) :
        signedMenuValue M j x ∈ pathRequestedParts steps used colorSteps draw l := by
      fin_cases l
      · exact h0 (hPart _ hl)
      · exact h1 (hPart _ hl)
      · exact h2 (hPart _ hl)
    exact hAt _ rfl

theorem exists_path_statistics_and_signed_menus (steps used colorSteps : Finset (ZMod n))
    (hZero : 0 ∈ steps) (hUsed : used ⊆ steps)
    (hSteps : steps.card = 4) (hActual : used.card = 3) (hColors : colorSteps.card = 2)
    {p t d : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/64) (ht : 0 ≤ t) (ht' : t*146 ≤ 1) (hN : 6800 ≤ n)
    (hBound : (3+12*(n : ℝ))*(4*Real.exp (-(t*d)+(n : ℝ)*(t*146)^2)) +
      (1+6*(n : ℝ))^10*(2*Real.exp (-((n : ℝ)*(pathMenuProbability p)^2/(64*730^2)))) < 1) :
    ∃ draw : ZMod n → PathCoin, PathStatisticsGood steps used colorSteps p d draw ∧
      PathMenuSuccess steps used colorSteps p draw :=
  exists_path_raw_statistics_and steps used colorSteps hUsed hSteps hActual hColors hp hp' ht ht'
    (PathMenuSuccess steps used colorSteps p)
    (fun _ _ _ hx hy hz hx' hy' hz' hqx hqy hqz _ =>
      (add_le_add le_rfl (path_menu_failure_bound steps used colorSteps hZero hUsed hSteps.le hColors.le hN
        hp (by linarith) hx hy hz hx' hy' hz' hqx hqy hqz)).trans_lt hBound)

theorem exists_path_statistics_menus_and (steps used colorSteps : Finset (ZMod n))
    (hZero : 0 ∈ steps) (hUsed : used ⊆ steps)
    (hSteps : steps.card = 4) (hActual : used.card = 3) (hColors : colorSteps.card = 2)
    {p t d : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/64) (ht : 0 ≤ t) (ht' : t*146 ≤ 1) (hN : 6800 ≤ n)
    (extra : (ZMod n → PathCoin) → Prop) (e : ℝ)
    (hExtra : ∀ (qx qy qz : ℝ) (hx : 0 ≤ qx) (hy : 0 ≤ qy) (hz : 0 ≤ qz)
        (hx' : qx ≤ 1/4) (hy' : qy ≤ 1/4) (hz' : qz ≤ 1/4),
      p/3 ≤ qx → p ≤ qy → p ≤ qz →
      (∀ x i, (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
        (fun draw => x ∈ pathModel steps used colorSteps draw i) = p) →
      (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
        (fun draw => ¬extra draw) ≤ e)
    (hBound : (3+12*(n : ℝ))*(4*Real.exp (-(t*d)+(n : ℝ)*(t*146)^2)) +
      (1+6*(n : ℝ))^10*(2*Real.exp (-((n : ℝ)*(pathMenuProbability p)^2/(64*730^2))))+e < 1) :
    ∃ draw : ZMod n → PathCoin, PathStatisticsGood steps used colorSteps p d draw ∧
      PathMenuSuccess steps used colorSteps p draw ∧ extra draw := by
  apply exists_path_raw_statistics_and steps used colorSteps hUsed hSteps hActual hColors hp hp' ht ht'
    (fun draw => PathMenuSuccess steps used colorSteps p draw ∧ extra draw)
  intro qx qy qz hx hy hz hx' hy' hz' hqx hqy hqz hDensity
  let law := FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')
  have hUnion : law.probability (fun draw => ¬(PathMenuSuccess steps used colorSteps p draw ∧ extra draw)) ≤
      (1+6*(n : ℝ))^10*(2*Real.exp (-((n : ℝ)*(pathMenuProbability p)^2/(64*730^2))))+e := by
    rw [show (fun draw => ¬(PathMenuSuccess steps used colorSteps p draw ∧ extra draw)) =
      (fun draw => ¬PathMenuSuccess steps used colorSteps p draw ∨ ¬extra draw) from funext (fun _ => propext (by tauto))]
    exact (FiniteLaw.probability_or_le law _ _).trans (add_le_add
      (path_menu_failure_bound steps used colorSteps hZero hUsed hSteps.le hColors.le hN hp (by linarith)
        hx hy hz hx' hy' hz' hqx hqy hqz) (hExtra qx qy qz hx hy hz hx' hy' hz' hqx hqy hqz hDensity))
  exact (add_le_add le_rfl hUnion).trans_lt (by simpa only [add_assoc] using hBound)

end

end HarmoniousTrees.CompactDense
