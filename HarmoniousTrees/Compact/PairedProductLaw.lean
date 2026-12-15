module

public import HarmoniousTrees.Compact.ProductTail
public import HarmoniousTrees.Compact.LocalIndependence

@[expose] public section

/-! Regard reservations and their independent thinning coins as one independent coin per site. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {I C D : Type*} [Fintype I] [DecidableEq I] [Fintype C] [Fintype D]

def splitProductDraw (draw : I → C × D) : (I → C) × (I → D) :=
  (fun i => (draw i).1,fun i => (draw i).2)

theorem split_paired_product_law (μ : I → FiniteLaw C) (ν : I → FiniteLaw D) :
    (FiniteLaw.product (fun i => (μ i).pair (ν i))).map splitProductDraw =
      (FiniteLaw.product μ).pair (FiniteLaw.product ν) := by
  classical
  apply FiniteLaw.ext_weight
  rintro ⟨f,g⟩
  rw [← FiniteLaw.probability_atom,← FiniteLaw.probability_atom,FiniteLaw.probability_map]
  have hMap : (fun x : I → C × D => splitProductDraw x = (f,g)) =
      (fun x : I → C × D => x = fun i => (f i,g i)) := by
    funext x
    apply propext
    constructor
    · intro h
      funext i
      exact Prod.ext (congrFun (congrArg Prod.fst h) i) (congrFun (congrArg Prod.snd h) i)
    · rintro rfl
      rfl
  rw [hMap,FiniteLaw.probability_atom,FiniteLaw.probability_atom]
  change (∏ i, (μ i).weight (f i)*(ν i).weight (g i)) =
    (∏ i, (μ i).weight (f i))*(∏ i, (ν i).weight (g i))
  rw [prod_mul_distrib]

theorem pair_probability_first {C D : Type*} [Fintype C] [Fintype D] (μ : FiniteLaw C)
    (ν : FiniteLaw D) (event : C → Prop) :
    (μ.pair ν).probability (fun pair => event pair.1) = μ.probability event := by
  simpa only [and_true,FiniteLaw.probability_true,mul_one] using
    probability_pair_and μ ν event (fun _ => True)

theorem unavailable_second_probability_le {C D : Type*} [Fintype C] [Fintype D] (μ : FiniteLaw C)
    (ν : FiniteLaw D) (good : C → D → Prop) :
    μ.probability (fun x => ¬∃ y, good x y) ≤ (μ.pair ν).probability (fun p => ¬good p.1 p.2) := by
  rw [← pair_probability_first μ ν (fun x => ¬∃ y, good x y)]
  exact FiniteLaw.probability_mono _ (fun p h => fun hh => h ⟨p.2,hh⟩)

theorem independent_of_disjoint_product_sites [Nonempty C] (μ : I → FiniteLaw C)
    (S T : Finset I) (hDisj : Disjoint S T) (A B : (I → C) → Prop)
    (hA : ∀ x y, (∀ i ∈ S, x i=y i) → (A x ↔ A y))
    (hB : ∀ x y, (∀ i ∈ T, x i=y i) → (B x ↔ B y)) :
    (FiniteLaw.product μ).probability (fun x => A x ∧ B x) =
      (FiniteLaw.product μ).probability A*(FiniteLaw.product μ).probability B := by
  let law := FiniteLaw.product μ
  let copy := FiniteLaw.product (fun _ : I => law)
  let diag (x : I → I → C) (i : I) := x i i
  have hMap : copy.map diag = law := product_diagonal μ
  have ha (x y : I → I → C) (h : ∀ i ∈ S, x i=y i) : A (diag x) ↔ A (diag y) :=
    hA _ _ (fun i hi => congrFun (h i hi) i)
  have hb (x y : I → I → C) (h : ∀ i ∈ T, x i=y i) : B (diag x) ↔ B (diag y) :=
    hB _ _ (fun i hi => congrFun (h i hi) i)
  change law.probability _ = law.probability A*law.probability B
  rw [← hMap,FiniteLaw.probability_map,FiniteLaw.probability_map,FiniteLaw.probability_map]
  exact independent_of_disjoint_sites law S T hDisj (fun x => A (diag x)) (fun x => B (diag x)) ha hb

end

end HarmoniousTrees.CompactDense
