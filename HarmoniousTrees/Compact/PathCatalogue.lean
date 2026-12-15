module

public import HarmoniousTrees.Compact.DenseModels
public import HarmoniousTrees.Compact.LocalIndependence

@[expose] public section

/-! Compatible path-model demands can be enforced by independent coin conditions. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def suppressLabelMarks (labelSteps X Y : Finset G) : Finset G :=
  X.biUnion (fun x => (blockingOffsets labelSteps).image (x + ·)) ∪
    Y.biUnion (fun y => labelSteps.image (y - ·))

def suppressColorMarks (colorSteps Z : Finset G) : Finset G :=
  Z.biUnion (fun z => (blockingOffsets colorSteps).image (z + ·))

def markRequirement (yes no : Finset G) (x : G) (coin : Bool) : Prop :=
  (x ∈ yes → coin = true) ∧ (x ∈ no → coin = false)

private theorem mark_requirement_probability (yes no : Finset G) (hDisj : Disjoint yes no) (x : G)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/4) :
    (bernoulliLaw q hq hq').probability (markRequirement yes no x) =
      (if x ∈ yes then q else 1)*(if x ∈ no then 1-q else 1) := by
  classical
  by_cases hY : x ∈ yes
  · have hN : x ∉ no := fun hn => disjoint_left.mp hDisj hY hn
    have hEq : markRequirement yes no x = (fun c => c = true) := by
      funext c
      exact propext (by simp [markRequirement,hY,hN])
    rw [hEq,FiniteLaw.probability_atom]
    simp [bernoulliLaw,bernoulliWeight,hY,hN]
  · by_cases hN : x ∈ no
    · have hEq : markRequirement yes no x = (fun c => c = false) := by
        funext c
        exact propext (by simp [markRequirement,hY,hN])
      rw [hEq,FiniteLaw.probability_atom]
      simp [bernoulliLaw,bernoulliWeight,hY,hN]
    · have hEq : markRequirement yes no x = (fun _ => True) := by
        funext c
        exact propext (by simp [markRequirement,hY,hN])
      simp [hEq,hY,hN,FiniteLaw.probability_true]

theorem compatible_path_demands_probability (labelSteps actualSteps colorSteps X Y Z : Finset G)
    (hX : Disjoint X (suppressLabelMarks labelSteps X Y))
    (hZ : Disjoint Z (suppressColorMarks colorSteps Z))
    {qx qy qz : ℝ} (hx : 0 ≤ qx) (hy : 0 ≤ qy) (hz : 0 ≤ qz)
    (hx' : qx ≤ 1/4) (hy' : qy ≤ 1/4) (hz' : qz ≤ 1/4) :
    qx^X.card * qy^Y.card * qz^Z.card *
        (1-qx)^(suppressLabelMarks labelSteps X Y).card *
        (1-qz)^(suppressColorMarks colorSteps Z).card ≤
      (FiniteLaw.product (fun _ : G => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
        (fun draw => X ⊆ pathStarts labelSteps draw ∧
          Y ⊆ pathModel labelSteps actualSteps colorSteps draw 1 ∧
          Z ⊆ pathModel labelSteps actualSteps colorSteps draw 2) := by
  classical
  let A := suppressLabelMarks labelSteps X Y
  let B := suppressColorMarks colorSteps Z
  let req (i : G) (coin : PathCoin) : Prop :=
    markRequirement X A i coin.1 ∧ (markRequirement Y ∅ i coin.2.1 ∧ markRequirement Z B i coin.2.2)
  let μ := pathCoinLaw qx qy qz hx hy hz hx' hy' hz'
  let law := FiniteLaw.product (fun _ : G => μ)
  apply LE.le.trans _ (FiniteLaw.probability_mono law (E := fun draw => ∀ i ∈ (univ : Finset G), req i (draw i)) ?_)
  · rw [product_probability_on_sites (fun _ => μ) univ req]
    have hAtom (i : G) : μ.probability (req i) =
        ((if i ∈ X then qx else 1)*(if i ∈ A then 1-qx else 1)) *
        ((if i ∈ Y then qy else 1) *
        ((if i ∈ Z then qz else 1)*(if i ∈ B then 1-qz else 1))) := by
      change ((bernoulliLaw qx hx hx').pair ((bernoulliLaw qy hy hy').pair (bernoulliLaw qz hz hz'))).probability
        (fun coin => markRequirement X A i coin.1 ∧
          (markRequirement Y ∅ i coin.2.1 ∧ markRequirement Z B i coin.2.2)) = _
      rw [probability_pair_and (bernoulliLaw qx hx hx') ((bernoulliLaw qy hy hy').pair (bernoulliLaw qz hz hz'))
          (markRequirement X A i) (fun d => markRequirement Y ∅ i d.1 ∧ markRequirement Z B i d.2),
        probability_pair_and (bernoulliLaw qy hy hy') (bernoulliLaw qz hz hz')
          (markRequirement Y ∅ i) (markRequirement Z B i),
        mark_requirement_probability X A hX i hx hx',
        mark_requirement_probability Y ∅ (disjoint_empty_right _) i hy hy',
        mark_requirement_probability Z B hZ i hz hz']
      simp
    simp_rw [hAtom,prod_mul_distrib,← prod_filter,prod_const]
    have hSelect (S : Finset G) : univ.filter (fun x => x ∈ S) = S := by ext x; simp
    simp only [hSelect]
    change _ ≤ qx^X.card * (1-qx)^A.card * (qy^Y.card * (qz^Z.card * (1-qz)^B.card))
    apply le_of_eq
    ring
  · intro draw h
    have hSite (i : G) := h i (mem_univ i)
    refine ⟨?_,?_,?_⟩
    · intro x hxMem
      apply mem_filter.mpr
      refine ⟨mem_univ _,(hSite x).1.1 hxMem,?_⟩
      intro d hd
      exact (hSite (x+d)).1.2 (mem_union_left _ (mem_biUnion.mpr ⟨x,hxMem,mem_image_of_mem _ hd⟩))
    · intro y hyMem
      change y ∈ univ.filter (fun z => (draw z).2.1 = true ∧ z ∉ translates (pathStarts labelSteps draw) labelSteps)
      apply mem_filter.mpr
      refine ⟨mem_univ _,(hSite y).2.1.1 hyMem,?_⟩
      intro hUsed
      obtain ⟨d,hd,hStart⟩ := (mem_translated_starts labelSteps labelSteps draw y).mp hUsed
      have hNo := (hSite (y-d)).1.2 (mem_union_right _ (mem_biUnion.mpr ⟨y,hyMem,mem_image_of_mem _ hd⟩))
      have hYes : (draw (y-d)).1 = true := hStart.1
      rw [hYes] at hNo
      contradiction
    · intro z hzMem
      change z ∈ univ.filter (retainedMark colorSteps (fun i => (draw i).2.2))
      refine mem_filter.mpr ⟨mem_univ _,(hSite z).2.2.1 hzMem,fun d hd => ?_⟩
      exact (hSite (z+d)).2.2.2 (mem_biUnion.mpr ⟨z,hzMem,mem_image_of_mem _ hd⟩)

end

end HarmoniousTrees.CompactDense
