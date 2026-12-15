module

public import HarmoniousTrees.Compact.ProductTail
public import HarmoniousTrees.Compact.LocalIndependence

@[expose] public section

/-! Equalize the marginal retention probabilities of the star-child positions. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {G Ω : Type*} [Fintype G] [DecidableEq G] [Fintype Ω]

def unrestrictedCoin (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) : FiniteLaw Bool where
  weight := bernoulliWeight p
  nonnegative c := by
    cases c
    · simpa [bernoulliWeight] using sub_nonneg.mpr hp'
    · simpa [bernoulliWeight] using hp
  total := by rw [Fintype.sum_bool]; simp [bernoulliWeight]

def starEligible (A D : Ω → Finset G) (π : G ≃ G) (g : G) (sample : Ω) : Prop :=
  g ∉ A sample ∧ π g ∉ D sample

def starPositions (A D : Ω → Finset G) (π : G ≃ G) (ω : Ω × (G → Bool)) : Finset G := by
  classical
  exact univ.filter (fun x => starEligible A D π x ω.1 ∧ ω.2 x = true)

theorem star_thinning_product_law (μ : FiniteLaw Ω) (A D : Ω → Finset G) (π : G ≃ G)
    {p : ℝ} (hp : 0 ≤ p) (hP : ∀ g, p ≤ μ.probability (starEligible A D π g)) :
    ∃ coins : G → FiniteLaw Bool,
      let draw := μ.pair (FiniteLaw.product coins)
      (∀ g, draw.probability (fun x => g ∈ starPositions A D π x) = p) ∧
      (∀ g, draw.probability (fun x => g ∈ univ \ (A x.1 ∪ starPositions A D π x)) =
        1-μ.probability (fun a => g ∈ A a)-p) ∧
      ∀ g, draw.probability (fun x => g ∈ univ \ (D x.1 ∪ (starPositions A D π x).map π.toEmbedding)) =
        1-μ.probability (fun a => g ∈ D a)-p := by
  classical
  let q (g : G) := μ.probability (starEligible A D π g)
  let chance (g : G) := p/q g
  have hq (g : G) : 0 ≤ q g := μ.probability_nonnegative _
  have hChance (g : G) : chance g ≤ 1 := by
    by_cases h : q g = 0
    · simp [chance,h]
    · exact (div_le_one ((hq g).lt_of_ne (Ne.symm h))).mpr (hP g)
  let ν (g : G) := unrestrictedCoin (chance g) (div_nonneg hp (hq g)) (hChance g)
  let law := μ.pair (FiniteLaw.product ν)
  have hJ (g : G) : law.probability (fun x => g ∈ starPositions A D π x) = p := by
    have hEq (x : Ω × (G → Bool)) : g ∈ starPositions A D π x ↔ starEligible A D π g x.1 ∧ x.2 g = true := by
      simp [starPositions]
    simp_rw [hEq]
    have hFactor : law.probability (fun x => starEligible A D π g x.1 ∧ x.2 g = true) =
        q g*(FiniteLaw.product ν).probability (fun coins => coins g = true) :=
      probability_pair_and μ (FiniteLaw.product ν) (starEligible A D π g) (fun coins => coins g = true)
    rw [hFactor,product_coordinate_atom ν g true]
    change q g * chance g = p
    by_cases h : q g = 0
    · have hLe := hP g
      change p ≤ q g at hLe
      rw [h] at hLe
      have hp' := le_antisymm hLe hp
      simp [h,hp']
    · dsimp only [chance]
      field_simp
  have hDisjointUnion (P Q : (Ω × (G → Bool)) → Prop) (h : ∀ x, ¬(P x ∧ Q x)) :
      law.probability (fun x => ¬(P x ∨ Q x)) = 1-law.probability P-law.probability Q := by
    rw [FiniteLaw.probability_not]
    have hSum : law.probability (fun x => P x ∨ Q x) = law.probability P+law.probability Q := by
      simp only [FiniteLaw.probability,← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      by_cases hP : P x <;> by_cases hQ : Q x
      · exact (h x ⟨hP,hQ⟩).elim
      · simp [hP,hQ]
      · simp [hP,hQ]
      · simp [hP,hQ]
    rw [hSum]
    ring
  have hOld (P : Ω → Prop) : law.probability (fun x => P x.1) = μ.probability P := by
    simpa only [and_true,FiniteLaw.probability_true,mul_one] using
      probability_pair_and μ (FiniteLaw.product ν) P (fun _ => True)
  refine ⟨ν,hJ,?_ ,?_⟩
  · intro g
    have hDisj (x : Ω × (G → Bool)) : ¬(g ∈ A x.1 ∧ g ∈ starPositions A D π x) := by
      rintro ⟨hA,hJ'⟩
      exact ((mem_filter.mp hJ').2.1.1) hA
    have hEq (x : Ω × (G → Bool)) :
        g ∈ univ \ (A x.1 ∪ starPositions A D π x) ↔ ¬(g ∈ A x.1 ∨ g ∈ starPositions A D π x) := by simp
    simp_rw [hEq]
    rw [hDisjointUnion _ _ hDisj,hOld (fun a => g ∈ A a),hJ]
  · intro g
    let y := π.symm g
    have hMap (x : Ω × (G → Bool)) :
        g ∈ (starPositions A D π x).map π.toEmbedding ↔ y ∈ starPositions A D π x := by
      simp [y,mem_map_equiv]
    have hDisj (x : Ω × (G → Bool)) : ¬(g ∈ D x.1 ∧ y ∈ starPositions A D π x) := by
      rintro ⟨hD,hJ'⟩
      apply ((mem_filter.mp hJ').2.1.2)
      simpa [y] using hD
    have hEq (x : Ω × (G → Bool)) :
        g ∈ univ \ (D x.1 ∪ (starPositions A D π x).map π.toEmbedding) ↔
          ¬(g ∈ D x.1 ∨ y ∈ starPositions A D π x) := by
      simp only [mem_sdiff,mem_univ,true_and,mem_union,hMap]
    simp_rw [hEq]
    rw [hDisjointUnion _ _ hDisj,hOld (fun a => g ∈ D a),hJ]

theorem star_thinning_law (μ : FiniteLaw Ω) (A D : Ω → Finset G) (π : G ≃ G)
    {p : ℝ} (hp : 0 ≤ p) (hP : ∀ g, p ≤ μ.probability (starEligible A D π g)) :
    ∃ draw : FiniteLaw (Ω × (G → Bool)),
      (∀ g, draw.probability (fun x => g ∈ starPositions A D π x) = p) ∧
      (∀ g, draw.probability (fun x => g ∈ univ \ (A x.1 ∪ starPositions A D π x)) =
        1-μ.probability (fun a => g ∈ A a)-p) ∧
      ∀ g, draw.probability (fun x => g ∈ univ \ (D x.1 ∪ (starPositions A D π x).map π.toEmbedding)) =
        1-μ.probability (fun a => g ∈ D a)-p := by
  obtain ⟨coins,h⟩ := star_thinning_product_law μ A D π hp hP
  exact ⟨μ.pair (FiniteLaw.product coins),h⟩

end

end HarmoniousTrees.CompactDense
