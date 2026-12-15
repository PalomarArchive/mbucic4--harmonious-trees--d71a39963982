module

public import HarmoniousTrees.Compact.LeafStatistics
public import HarmoniousTrees.Compact.AffineCatalogue
public import HarmoniousTrees.HallPaigeFanProbability

@[expose] public section

/-! One-variable affine membership lists in the compact leaf model. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {n : ℕ} [NeZero n] {J : Type*} [DecidableEq J]

theorem leaf_joint_request_probability (requests : Finset J) (value : J → ZMod n)
    (wanted : J → Fin 3) (hInj : Set.InjOn value (requests : Set J))
    (hChannel : ∀ j ∈ requests, wanted j ≠ 0) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4) :
    (FiniteLaw.product (fun _ : ZMod n => exteriorLaw p hp hp')).probability
      (fun draw => ∀ j ∈ requests, draw (value j) = wanted j) = p^requests.card := by
  classical
  let μ := exteriorLaw p hp hp'
  let law := FiniteLaw.product (fun _ : ZMod n => μ)
  let emb : requests ↪ ZMod n := ⟨fun j => value j.val,
    fun x y h => Subtype.ext (hInj x.property y.property h)⟩
  let test (f : requests → Fin 3) := ∀ i : requests, f i = wanted i.val
  have hEvt : (fun draw : ZMod n → Fin 3 => ∀ j ∈ requests, draw (value j) = wanted j) =
      (fun draw => test (draw ∘ emb)) := by
    funext draw
    apply propext
    exact ⟨fun h x => h x.val x.property,fun h j hj => h ⟨j,hj⟩⟩
  change law.probability _ = _
  rw [hEvt,← FiniteLaw.probability_map law (fun draw => draw ∘ emb) test]
  change ((FiniteLaw.product (fun _ : ZMod n => μ)).map (fun draw => draw ∘ emb)).probability test = _
  rw [FiniteLaw.restrict_product_sites μ emb,show test = (fun f => ∀ i : requests, f i = wanted i.val) from rfl,
    FiniteLaw.product_probability_all (fun _ : requests => μ) (fun i c => c = wanted i.val)]
  simp_rw [FiniteLaw.probability_atom]
  have hAtom (i : requests) : μ.weight (wanted i.val) = p := by
    simp [μ,exteriorLaw,exteriorWeight,hChannel _ i.property]
  simp only [hAtom,prod_const,card_univ,Fintype.card_coe]

theorem leaf_affine_catalogue_tail (requests : Finset J) (k : J → ℤ) (c : J → ZMod n)
    (wanted : J → Fin 3) (hk : ∀ j ∈ requests, k j ≠ 0) (hChannel : ∀ j ∈ requests, wanted j ≠ 0)
    (choices : Finset (ZMod n))
    (hInjective : ∀ x ∈ choices, Set.InjOn (fun j => (k j : ZMod n)*x+c j) (requests : Set J))
    (K : ℕ) (hK : 0 < K) (hBudget : (∑ j ∈ requests, (k j).natAbs) ≤ K)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4) {t d : ℝ} (ht : 0 ≤ t) (htK : t*K ≤ 1) :
    (FiniteLaw.product (fun _ : ZMod n => exteriorLaw p hp hp')).probability
      (fun draw => ((successfulTrials choices (fun x f => ∀ j ∈ requests,
        f ((k j : ZMod n)*x+c j) = wanted j) draw).card : ℝ) ≤ choices.card*p^requests.card-d) ≤
      2*Real.exp (-(t*d)+(n : ℝ)*(t*K)^2) := by
  let offsets (_ : J) : Finset (ZMod n) := {0}
  have hLocal (x : ZMod n) (_ : x ∈ choices) (f g : ZMod n → Fin 3)
      (h : ∀ s ∈ affineSites requests k c offsets x, f s = g s) :
      (∀ j ∈ requests, f ((k j : ZMod n)*x+c j) = wanted j) ↔
      (∀ j ∈ requests, g ((k j : ZMod n)*x+c j) = wanted j) := by
    have hEq (j : J) (hj : j ∈ requests) : f ((k j : ZMod n)*x+c j) = g ((k j : ZMod n)*x+c j) := by
      apply h
      exact mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨0,mem_singleton_self _,by simp⟩⟩
    constructor
    · exact fun hf j hj => (hEq j hj).symm.trans (hf j hj)
    · exact fun hg j hj => (hEq j hj).trans (hg j hj)
  exact affine_catalogue_lower_tail (exteriorLaw p hp hp') requests k c offsets hk choices
    (fun x f => ∀ j ∈ requests, f ((k j : ZMod n)*x+c j) = wanted j) K hK
    (by simpa only [offsets,card_singleton,one_mul] using hBudget) hLocal ht htK
    (fun x hx => (leaf_joint_request_probability requests _ wanted (hInjective x hx) hChannel hp hp').ge)

end

end HarmoniousTrees.CompactDense
