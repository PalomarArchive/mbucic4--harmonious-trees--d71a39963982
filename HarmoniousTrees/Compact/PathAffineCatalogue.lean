module

public import HarmoniousTrees.Compact.PathCatalogueBounds
public import HarmoniousTrees.Compact.AffineCatalogue

@[expose] public section

/-! The one-variable affine catalogue in the path model. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {n : ℕ} [NeZero n] {J : Type*} [DecidableEq J]

def pathRequestedParts (steps used colorSteps : Finset (ZMod n)) (draw : ZMod n → PathCoin) :
    Triple (ZMod n) :=
  ![pathStarts steps draw, pathModel steps used colorSteps draw 1, pathModel steps used colorSteps draw 2]

theorem path_requested_membership_local (steps used colorSteps : Finset (ZMod n)) (hZero : 0 ∈ steps)
    (hUsed : used ⊆ steps) (i : Fin 3) (x : ZMod n) (u v : ZMod n → PathCoin)
    (h : ∀ a ∈ pathFootprintOffsets steps colorSteps, u (x+a) = v (x+a)) :
    x ∈ pathRequestedParts steps used colorSteps u i ↔ x ∈ pathRequestedParts steps used colorSteps v i := by
  fin_cases i
  · change x ∈ univ.filter (retainedMark steps (fun a => (u a).1)) ↔
      x ∈ univ.filter (retainedMark steps (fun a => (v a).1))
    simp only [mem_filter,mem_univ,true_and]
    apply retainedMark_local
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · simpa only [add_zero] using congrArg Prod.fst (h 0 (mem_insert_self _ _))
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      have hp : a ∈ pathFootprintOffsets steps colorSteps := by
        apply mem_insert_of_mem
        apply mem_union_right
        exact mem_biUnion.mpr ⟨0,hZero,mem_image.mpr ⟨a,mem_insert_of_mem ha,sub_zero _⟩⟩
      exact congrArg Prod.fst (h a hp)
  · exact path_membership_local steps used colorSteps hUsed x 1 u v h
  · exact path_membership_local steps used colorSteps hUsed x 2 u v h

def pathAffineSites (requests : Finset J) (k : J → ℤ) (c : J → ZMod n) (part : J → Fin 3)
    (x : ZMod n) : Triple (ZMod n) :=
  fun l => (requests.filter (fun j => part j=l)).image (fun j => (k j : ZMod n)*x+c j)

theorem path_affine_catalogue_tail (steps used colorSteps : Finset (ZMod n)) (hZero : 0 ∈ steps)
    (hUsed : used ⊆ steps) (hL : steps.card ≤ 4) (hC : colorSteps.card ≤ 2)
    (requests : Finset J) (k : J → ℤ) (c : J → ZMod n) (part : J → Fin 3)
    (hk : ∀ j ∈ requests, k j ≠ 0) (choices : Finset (ZMod n))
    (hCompatible : ∀ x ∈ choices, let S := pathAffineSites requests k c part x
      (S 0).card + (S 1).card + (S 2).card ≤ 10 ∧
      Disjoint (S 0) (suppressLabelMarks steps (S 0) (S 1)) ∧
      Disjoint (S 2) (suppressColorMarks colorSteps (S 2)))
    (K : ℕ) (hK : 0 < K)
    (hBudget : (∑ j ∈ requests, (pathFootprintOffsets steps colorSteps).card*(k j).natAbs) ≤ K)
    {p qx qy qz : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4)
    (hx : 0 ≤ qx) (hy : 0 ≤ qy) (hz : 0 ≤ qz)
    (hx' : qx ≤ 1/4) (hy' : qy ≤ 1/4) (hz' : qz ≤ 1/4)
    (hqx : p/3 ≤ qx) (hqy : p/3 ≤ qy) (hqz : p/3 ≤ qz)
    {t d : ℝ} (ht : 0 ≤ t) (htK : t*K ≤ 1) :
    let event (x : ZMod n) (draw : ZMod n → PathCoin) :=
      ∀ j ∈ requests, (k j : ZMod n)*x+c j ∈ pathRequestedParts steps used colorSteps draw (part j)
    (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
      (fun draw => ((successfulTrials choices event draw).card : ℝ) ≤ choices.card*((3/4 : ℝ)^160*(p/3)^10)-d) ≤
      2*Real.exp (-(t*d)+(n : ℝ)*(t*K)^2) := by
  classical
  let μ := pathCoinLaw qx qy qz hx hy hz hx' hy' hz'
  let law := FiniteLaw.product (fun _ : ZMod n => μ)
  let O := pathFootprintOffsets steps colorSteps
  let event (x : ZMod n) (draw : ZMod n → PathCoin) :=
    ∀ j ∈ requests, (k j : ZMod n)*x+c j ∈ pathRequestedParts steps used colorSteps draw (part j)
  have hLocal (x : ZMod n) (_ : x ∈ choices) (u v : ZMod n → PathCoin)
      (h : ∀ z ∈ affineSites requests k c (fun _ => O) x, u z = v z) : event x u ↔ event x v := by
    have hEq (j : J) (hj : j ∈ requests) :
        (k j : ZMod n)*x+c j ∈ pathRequestedParts steps used colorSteps u (part j) ↔
          (k j : ZMod n)*x+c j ∈ pathRequestedParts steps used colorSteps v (part j) :=
      path_requested_membership_local steps used colorSteps hZero hUsed (part j) ((k j : ZMod n)*x+c j) u v
        (fun a ha => h _ (mem_biUnion.mpr ⟨j,hj,mem_image_of_mem _ ha⟩))
    exact ⟨fun hu j hj => (hEq j hj).mp (hu j hj),fun hv j hj => (hEq j hj).mpr (hv j hj)⟩
  have hProb (x : ZMod n) (hxC : x ∈ choices) :
      (3/4 : ℝ)^160*(p/3)^10 ≤ law.probability (event x) := by
    let S := pathAffineSites requests k c part x
    obtain ⟨hCount,hX,hZ⟩ := hCompatible x hxC
    apply (path_request_chance_lower steps used colorSteps (S 0) (S 1) (S 2) hL hC hCount hX hZ
      hp hp' hx hy hz hx' hy' hz' hqx hqy hqz).trans
    apply FiniteLaw.probability_mono law
    intro draw ⟨h₀,h₁,h₂⟩ j hj
    have hPart (l : Fin 3) (hl : part j=l) : (k j : ZMod n)*x+c j ∈ S l :=
      mem_image_of_mem _ (mem_filter.mpr ⟨hj,hl⟩)
    have hAt (l : Fin 3) (hl : part j=l) :
        (k j : ZMod n)*x+c j ∈ pathRequestedParts steps used colorSteps draw l := by
      fin_cases l
      · exact h₀ (hPart _ hl)
      · exact h₁ (hPart _ hl)
      · exact h₂ (hPart _ hl)
    exact hAt (part j) rfl
  exact affine_catalogue_lower_tail μ requests k c (fun _ => O) hk choices event K hK
    hBudget hLocal ht htK hProb

end

end HarmoniousTrees.CompactDense
