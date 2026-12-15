module

public import HarmoniousTrees.Compact.DenseModels
public import HarmoniousTrees.Compact.LocalIndependence

@[expose] public section

/-! Marginals and independence between the path model's coin channels. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {G C D E J : Type*} [DecidableEq G] [Fintype G] [Fintype C] [Fintype D] [Fintype E] [DecidableEq J]

theorem product_pair_channel_probability (μ : FiniteLaw C) (ν : FiniteLaw D)
    (p : (G → C) → Prop) (q : (G → D) → Prop) :
    (FiniteLaw.product (fun _ : G => μ.pair ν)).probability
      (fun x => p (fun g => (x g).1) ∧ q (fun g => (x g).2)) =
      (FiniteLaw.product (fun _ : G => μ)).probability p *
      (FiniteLaw.product (fun _ : G => ν)).probability q := by
  rw [← pair_product_to_pointwise, FiniteLaw.probability_map]
  exact probability_pair_and _ _ p q

theorem product_left_channel_probability (μ : FiniteLaw C) (ν : FiniteLaw D)
    (p : (G → C) → Prop) :
    (FiniteLaw.product (fun _ : G => μ.pair ν)).probability (fun x => p (fun g => (x g).1)) =
      (FiniteLaw.product (fun _ : G => μ)).probability p := by
  simpa only [and_true,FiniteLaw.probability_true,mul_one] using
    product_pair_channel_probability μ ν p (fun _ => True)

theorem product_right_channel_probability (μ : FiniteLaw C) (ν : FiniteLaw D)
    (q : (G → D) → Prop) :
    (FiniteLaw.product (fun _ : G => μ.pair ν)).probability (fun x => q (fun g => (x g).2)) =
      (FiniteLaw.product (fun _ : G => ν)).probability q := by
  simpa only [true_and,FiniteLaw.probability_true,one_mul] using
    product_pair_channel_probability μ ν (fun _ => True) q

theorem product_last_channel_probability (μ : FiniteLaw C) (ν : FiniteLaw D) (ρ : FiniteLaw E)
    (p : (G → C × D) → Prop) (q : (G → E) → Prop) :
    (FiniteLaw.product (fun _ : G => μ.pair (ν.pair ρ))).probability
      (fun x => p (fun g => ((x g).1,(x g).2.1)) ∧ q (fun g => (x g).2.2)) =
      (FiniteLaw.product (fun _ : G => μ.pair ν)).probability p *
      (FiniteLaw.product (fun _ : G => ρ)).probability q := by
  classical
  let src := FiniteLaw.product (fun _ : G => μ.pair (ν.pair ρ))
  let dst := (FiniteLaw.product (fun _ : G => μ.pair ν)).pair (FiniteLaw.product (fun _ : G => ρ))
  let f (x : G → C × D × E) := ((fun g => ((x g).1,(x g).2.1)),(fun g => (x g).2.2))
  have hLaw : src.map f = dst := by
    apply FiniteLaw.ext_weight
    intro y
    let y' (g : G) := ((y.1 g).1,(y.1 g).2,y.2 g)
    have hEvent (x : G → C × D × E) : f x = y ↔ x = y' := by
      constructor
      · intro h
        funext g
        have h₁ := congrFun (congrArg Prod.fst h) g
        have h₂ := congrFun (congrArg Prod.snd h) g
        have e₁ : (x g).1 = (y.1 g).1 := congrArg (fun v : C × D => v.1) h₁
        have e₂ : (x g).2.1 = (y.1 g).2 := congrArg (fun v : C × D => v.2) h₁
        exact Prod.ext e₁ (Prod.ext e₂ h₂)
      · rintro rfl
        exact Prod.ext (funext (fun g => Prod.eta (y.1 g))) rfl
    rw [← FiniteLaw.probability_atom,FiniteLaw.probability_map]
    simp_rw [hEvent]
    rw [FiniteLaw.probability_atom]
    change (∏ g, μ.weight (y.1 g).1 * (ν.weight (y.1 g).2 * ρ.weight (y.2 g))) =
      (∏ g, μ.weight (y.1 g).1 * ν.weight (y.1 g).2)*(∏ g, ρ.weight (y.2 g))
    simp_rw [← mul_assoc _ _ (ρ.weight _),prod_mul_distrib]
  change src.probability (fun x => p (f x).1 ∧ q (f x).2) = _
  rw [← FiniteLaw.probability_map src f (fun y => p y.1 ∧ q y.2),hLaw]
  exact probability_pair_and _ _ p q

theorem probability_finite_disjoint_union (law : FiniteLaw C) (indices : Finset J) (E : J → C → Prop)
    (hDisj : ∀ i ∈ indices, ∀ j ∈ indices, ∀ x, E i x → E j x → i=j) :
    law.probability (fun x => ∃ j ∈ indices, E j x) = ∑ j ∈ indices, law.probability (E j) := by
  classical
  simp only [FiniteLaw.probability]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases hx : ∃ j ∈ indices, E j x
  · rw [ite_eq_left hx]
    obtain ⟨i,hi,hEi⟩ := hx
    rw [sum_eq_single i (fun j hj hne => ?_) (fun h => (h hi).elim), ite_eq_left hEi]
    rw [ite_eq_right (fun h => hne (hDisj j hj i hi x h hEi))]
  · rw [ite_eq_right hx]
    symm
    exact sum_eq_zero fun j hj => ite_eq_right (fun h => hx ⟨j,hj,h⟩)

variable [AddCommGroup G]

theorem translated_starts_density (steps used : Finset G) (hUsed : used ⊆ steps) (x : G)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/4) :
    (FiniteLaw.product (fun _ : G => bernoulliLaw q hq hq')).probability
      (fun marks => ∃ d ∈ used, retainedMark steps marks (x-d)) =
      used.card*(q*(1-q)^(blockingOffsets steps).card) := by
  let E (d : G) (marks : G → Bool) := retainedMark steps marks (x-d)
  have hDisj (d : G) (hd : d ∈ used) (e : G) (he : e ∈ used) (marks : G → Bool)
      (hx₁ : E d marks) (hx₂ : E e marks) : d=e :=
    (retained_translate_injective hx₁ hx₂ (hUsed hd) (hUsed he) (by simp)).2
  rw [probability_finite_disjoint_union _ used E hDisj]
  simp only [E,retainedMark_density,sum_const,nsmul_eq_mul]

private theorem coin_at_site_density (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1/4) (x : G) :
    (FiniteLaw.product (fun _ : G => bernoulliLaw q hq hq')).probability
      (fun mark => mark x = true) = q := by
  let μ := bernoulliLaw q hq hq'
  have hSet : (fun mark : G → Bool => mark x = true) =
      (fun mark : G → Bool => ∀ y ∈ ({x} : Finset G), mark y = true) := by
    funext mark
    exact propext (by simp)
  rw [hSet,product_probability_on_sites (fun _ => μ) {x} (fun _ c => c = true),prod_singleton,
    FiniteLaw.probability_atom]
  simp [μ,bernoulliLaw,bernoulliWeight]

/-- The compact path model has the expected three part densities after retaining
isolated starts and excluding all their reserved translates from the second part. -/
theorem path_model_density (steps used colorSteps : Finset G) (hUsed : used ⊆ steps) (x : G)
    {qx qy qz : ℝ} (hx : 0 ≤ qx) (hy : 0 ≤ qy) (hz : 0 ≤ qz)
    (hx' : qx ≤ 1/4) (hy' : qy ≤ 1/4) (hz' : qz ≤ 1/4) :
    let law := FiniteLaw.product (fun _ : G => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')
    (law.probability (fun draw => x ∈ pathModel steps used colorSteps draw 0) =
      used.card*(qx*(1-qx)^(blockingOffsets steps).card)) ∧
    (law.probability (fun draw => x ∈ pathModel steps used colorSteps draw 1) =
      qy*(1-steps.card*(qx*(1-qx)^(blockingOffsets steps).card))) ∧
    (law.probability (fun draw => x ∈ pathModel steps used colorSteps draw 2) =
      qz*(1-qz)^(blockingOffsets colorSteps).card) := by
  classical
  let μ := bernoulliLaw qx hx hx'
  let ν := bernoulliLaw qy hy hy'
  let ρ := bernoulliLaw qz hz hz'
  let law := FiniteLaw.product (fun _ : G => μ.pair (ν.pair ρ))
  change law.probability _ = _ ∧ law.probability _ = _ ∧ law.probability _ = _
  constructor
  · have hEvent (draw : G → PathCoin) : x ∈ pathModel steps used colorSteps draw 0 ↔
        ∃ d ∈ used, retainedMark steps (fun g => (draw g).1) (x-d) :=
      mem_translated_starts steps used draw x
    rw [show (fun draw => x ∈ pathModel steps used colorSteps draw 0) = _ from funext (fun d => propext (hEvent d))]
    rw [product_left_channel_probability μ (ν.pair ρ) (fun marks => ∃ d ∈ used, retainedMark steps marks (x-d))]
    exact translated_starts_density steps used hUsed x hx hx'
  · constructor
    · let p (marks : G → Bool) := ∃ d ∈ steps, retainedMark steps marks (x-d)
      let E (draw : G → Bool × Bool) := (draw x).1 = true
      have hEq (draw : G → PathCoin) : x ∈ pathModel steps used colorSteps draw 1 ↔
          ¬p (fun g => (draw g).1) ∧ E (fun g => (draw g).2) := by
        change x ∈ univ.filter (fun g => (draw g).2.1 = true ∧
          g ∉ translates (pathStarts steps draw) steps) ↔ _
        simp only [mem_filter,mem_univ,true_and,mem_translated_starts,p,E]
        exact and_comm
      rw [show (fun draw => x ∈ pathModel steps used colorSteps draw 1) = _ from funext (fun d => propext (hEq d))]
      rw [product_pair_channel_probability μ (ν.pair ρ) (fun marks => ¬p marks) E, FiniteLaw.probability_not]
      rw [show (FiniteLaw.product (fun _ : G => μ)).probability p = _ from
        translated_starts_density steps steps Subset.rfl x hx hx']
      rw [show (FiniteLaw.product (fun _ : G => ν.pair ρ)).probability E = qy from
        (product_left_channel_probability ν ρ (fun marks => marks x = true)).trans (coin_at_site_density qy hy hy' x)]
      ring
    · have hEq (draw : G → PathCoin) : x ∈ pathModel steps used colorSteps draw 2 ↔
          retainedMark colorSteps (fun g => (draw g).2.2) x := by
        change x ∈ univ.filter (retainedMark colorSteps (fun g => (draw g).2.2)) ↔ _
        simp
      rw [show (fun draw => x ∈ pathModel steps used colorSteps draw 2) = _ from funext (fun d => propext (hEq d))]
      rw [product_right_channel_probability μ (ν.pair ρ)
        (fun draw => retainedMark colorSteps (fun g => (draw g).2) x)]
      rw [product_right_channel_probability ν ρ (fun marks => retainedMark colorSteps marks x)]
      exact retainedMark_density colorSteps x qz hz hz'

end

end HarmoniousTrees.CompactDense
