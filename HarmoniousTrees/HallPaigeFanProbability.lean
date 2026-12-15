module

public import HarmoniousTrees.DenseFirstLaw

@[expose] public section

open Finset
open scoped BigOperators

namespace HarmoniousTrees.DenseExact

noncomputable section

theorem FiniteLaw.probability_true {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω) :
    μ.probability (fun _ => True) = 1 := by
  unfold FiniteLaw.probability
  simpa using μ.total

/-- Restricting an independent product to an embedded set of sites
preserves the independent, equal one-site law. -/
theorem FiniteLaw.restrict_product_sites {I J C : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype C] (μ : FiniteLaw C) (f : I ↪ J) :
    (FiniteLaw.product (fun _ : J => μ)).map (fun x => x ∘ f) = FiniteLaw.product (fun _ : I => μ) := by
  classical
  apply FiniteLaw.ext_weight
  intro y
  rw [← FiniteLaw.probability_atom _ y, FiniteLaw.probability_map]
  let E (j : J) (c : C) := ∀ i, f i = j → c = y i
  have hEvent (x : J → C) : x ∘ f = y ↔ ∀ j, E j (x j) := by
    constructor
    · intro h j i hij
      subst j
      exact congrFun h i
    · intro h
      funext i
      exact h (f i) i rfl
  simp_rw [hEvent]
  rw [FiniteLaw.product_probability_all]
  have hOn (i : I) : μ.probability (E (f i)) = μ.weight (y i) := by
    have hEq (c : C) : E (f i) c ↔ c = y i := by
      constructor
      · intro h
        exact h i rfl
      · intro h k hk
        rwa [f.injective hk]
    rw [show E (f i) = (fun c => c = y i) from funext (fun c => propext (hEq c))]
    exact FiniteLaw.probability_atom μ _
  have hOff (j : J) (hj : j ∉ univ.map f) : μ.probability (E j) = 1 := by
    have hEmpty (c : C) : E j c ↔ True := by
      constructor
      · simp
      · intro _ i hi
        exact (hj (Finset.mem_map.2 ⟨i, mem_univ i, hi⟩)).elim
    rw [show E j = (fun _ => True) from funext (fun c => propext (hEmpty c))]
    exact FiniteLaw.probability_true μ
  rw [← Finset.prod_subset (Finset.subset_univ (univ.map f)) (fun j _ h => hOff j h),
    Finset.prod_map]
  change (∏ i, μ.probability (E (f i))) = ∏ i, μ.weight (y i)
  simp_rw [hOn]

private theorem FiniteLaw.map_comp {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (μ : FiniteLaw A) (f : A → B) (g : B → C) : (μ.map f).map g = μ.map (g ∘ f) := by
  apply FiniteLaw.ext_weight
  intro c
  rw [← FiniteLaw.probability_atom, ← FiniteLaw.probability_atom (μ.map (g ∘ f))]
  simp only [FiniteLaw.probability_map, Function.comp_apply]

def pairSites {I J C : Type*} (f : I × Bool ↪ J) (x : J → C) (i : I) : C × C :=
  (x (f (i, false)), x (f (i, true)))

/-- Pairing disjoint sites into ordered pairs gives a product of the two-site
laws. -/
theorem FiniteLaw.product_pair_sites {I J C : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype C] (μ : FiniteLaw C) (f : I × Bool ↪ J) :
    (FiniteLaw.product (fun _ : J => μ)).map (pairSites f) = FiniteLaw.product (fun _ : I => μ.pair μ) := by
  classical
  let g (x : I × Bool → C) (i : I) : C × C := (x (i, false), x (i, true))
  have hComp : g ∘ (fun x => x ∘ f) = pairSites f := rfl
  rw [← hComp, ← FiniteLaw.map_comp, FiniteLaw.restrict_product_sites]
  apply FiniteLaw.ext_weight
  intro y
  let y' (i : I × Bool) := if i.2 then (y i.1).2 else (y i.1).1
  have hEvent (x : I × Bool → C) : g x = y ↔ x = y' := by
    constructor
    · intro h
      funext a
      obtain ⟨i, b⟩ := a
      cases b
      · exact congrArg Prod.fst (congrFun h i)
      · exact congrArg Prod.snd (congrFun h i)
    · rintro rfl
      funext i
      exact Prod.eta (y i)
  rw [← FiniteLaw.probability_atom _ y, FiniteLaw.probability_map]
  simp_rw [hEvent]
  rw [FiniteLaw.probability_atom]
  change (∏ a : I × Bool, μ.weight (y' a)) = ∏ i : I, μ.weight (y i).1 * μ.weight (y i).2
  rw [Fintype.prod_prod_type]
  exact Finset.prod_congr rfl (fun i _ => by simp [y', mul_comm])

def orbitLabelLaw (q : ℝ) (h₀ : 0 ≤ q) (h₁ : 3*q ≤ 1) : FiniteLaw (Option (Fin 3)) where
  weight a := if a = none then 1 - 3*q else q
  nonnegative a := by split <;> linarith
  total := by
    rw [Fintype.sum_option]
    simp

def goodPair (i j : Fin 3) (z : Option (Fin 3) × Option (Fin 3)) : Prop := z = (some i, some j)

theorem orbit_pair_tail {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (f : I × Bool ↪ J) (i j : Fin 3)
    (q : ℝ) (hq : 0 ≤ q) (h₁ : 3*q ≤ 1) :
    (FiniteLaw.product (fun _ : J => orbitLabelLaw q hq h₁)).probability
        (fun x => ((sampledSet (goodPair i j) (pairSites f x)).card : ℝ) ≤ (Fintype.card I : ℝ) * q^2 / 2) ≤
      2 * Real.exp (-((Fintype.card I : ℝ) * q^4 / 16)) := by
  classical
  let μ := orbitLabelLaw q hq h₁
  let n : ℝ := Fintype.card I
  have hP : (μ.pair μ).probability (goodPair i j) = q^2 := by
    unfold goodPair
    rw [FiniteLaw.probability_atom]
    change μ.weight (some i) * μ.weight (some j) = q^2
    simp [μ, orbitLabelLaw, pow_two]
  have hQ : q ≤ 1 := by linarith
  have hSq : q^2 ≤ 1 := by nlinarith
  have hT₁ : 0 ≤ q^2 / 4 := by positivity
  have hT₂ : q^2 / 4 ≤ 1 := by linarith
  have hTail := sampledSet_card_tail (G := I) (μ.pair μ) (goodPair i j) (sq_nonneg q) hSq hP hT₁ hT₂ (n*q^2/2)
  change (FiniteLaw.product (fun _ : J => μ)).probability _ ≤ _
  have hMap := FiniteLaw.probability_map (FiniteLaw.product (fun _ : J => μ)) (pairSites f)
    (fun x => ((sampledSet (goodPair i j) x).card : ℝ) ≤ (Fintype.card I : ℝ)*q^2/2)
  rw [← hMap, FiniteLaw.product_pair_sites]
  refine (FiniteLaw.probability_mono _ (fun x hx => ?_)).trans (hTail.trans_eq ?_)
  · have hn : 0 ≤ n := by positivity
    exact (by linarith : n*q^2/2 ≤ -(((sampledSet (goodPair i j) x).card : ℝ) - n*q^2)).trans
      (neg_le_abs _)
  · congr 2
    dsimp only [n]
    ring

theorem FiniteLaw.probability_exists_le_sum {Ω I : Type*} [Fintype Ω] [Fintype I]
    (μ : FiniteLaw Ω) (E : I → Ω → Prop) :
    μ.probability (fun ω => ∃ i, E i ω) ≤ ∑ i, μ.probability (E i) := by
  classical
  unfold FiniteLaw.probability
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : ∃ i, E i x
  · rw [ite_eq_left hx]
    obtain ⟨i, hi⟩ := hx
    have hOne := Finset.single_le_sum (f := fun j => if E j x then μ.weight x else 0)
      (fun j _ => by split <;> simp [μ.nonnegative x]) (mem_univ i)
    rwa [ite_eq_left hi] at hOne
  · rw [ite_eq_right hx]
    exact Finset.sum_nonneg (fun j _ => by split <;> simp [μ.nonnegative x])

theorem FiniteLaw.exists_outside_two_events {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) (E F : Ω → Prop)
    (h : μ.probability E + μ.probability F < 1) : ∃ x, ¬E x ∧ ¬F x := by
  classical
  let event (b : Bool) := if b then E else F
  have hBound := μ.probability_exists_le_sum event
  have hSum : ∑ b, μ.probability (event b) = μ.probability E + μ.probability F := by
    rw [Fintype.sum_bool]
    simp [event,add_comm]
  by_contra! hNo
  have hAll : (fun x => ∃ b, event b x) = fun _ => True := by
    funext x
    apply propext
    refine ⟨fun _ => trivial,fun _ => ?_⟩
    by_cases hx : E x
    · exact ⟨true,by simpa [event] using hx⟩
    · exact ⟨false,by simpa [event] using hNo x hx⟩
  rw [hAll,μ.probability_true,hSum] at hBound
  exact (not_lt.mpr hBound) h

end

end HarmoniousTrees.DenseExact
