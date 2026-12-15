module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Tactic

@[expose] public section

/-! The contraction which makes the corrected type counts exact. -/

namespace HarmoniousTrees.Compact

open Finset
open scoped BigOperators

variable {I : Type*} [Fintype I]

def typeBox (θ ε : I → ℝ) : Set (PiLp 1 (fun _ : I => ℝ)) :=
  {β | (∑ i, β i) = ∑ i, θ i ∧ ∀ i, |β i - θ i| ≤ ε i}

private theorem typeBox_closed (θ ε : I → ℝ) : IsClosed (typeBox θ ε) := by
  let total (β : PiLp 1 (fun _ : I => ℝ)) := ∑ i, β i
  let strip (i : I) := {β : PiLp 1 (fun _ : I => ℝ) | |β i - θ i| ≤ ε i}
  have ht : Continuous total := continuous_finsetSum _ (fun i _ => PiLp.continuous_apply 1 (fun _ : I => ℝ) i)
  have hs (i : I) : IsClosed (strip i) :=
    isClosed_le (((PiLp.continuous_apply 1 (fun _ : I => ℝ) i).sub continuous_const).abs) continuous_const
  have hEq : typeBox θ ε = {β | total β = total (WithLp.toLp 1 θ)} ∩ ⋂ i, strip i := by
    ext β
    simp [typeBox, total, strip]
  rw [hEq]
  exact (isClosed_eq ht continuous_const).inter (isClosed_iInter hs)

private theorem l1_dist (β γ : PiLp 1 (fun _ : I => ℝ)) :
    dist β γ = ∑ i, |β i - γ i| := by
  rw [PiLp.dist_eq_sum (by norm_num : 0 < (1 : ENNReal).toReal)]
  simp [Real.dist_eq]

/-- If the matrix construction returns mass close to the requested type
vector, with a contracting correction term, one request has exactly the
desired output type vector. -/
theorem exists_exact_type_vector (θ ε : I → ℝ) (y : (I → ℝ) → (I → ℝ))
    (hRadius : ∀ i, 0 ≤ ε i) {K : NNReal} (hK : K < 1)
    (hSum : ∀ β ∈ typeBox θ ε, (∑ i, y (fun j => β j) i) = ∑ i, θ i)
    (hError : ∀ β ∈ typeBox θ ε, ∀ i, |β i - y (fun j => β j) i| ≤ ε i)
    (hContract : ∀ β ∈ typeBox θ ε, ∀ γ ∈ typeBox θ ε,
      (∑ i, |(β i - y (fun j => β j) i) - (γ i - y (fun j => γ j) i)|) ≤
        (K : ℝ) * ∑ i, |β i - γ i|) :
    ∃ β ∈ typeBox θ ε, ∀ i, y (fun j => β j) i = θ i := by
  let T (β : PiLp 1 (fun _ : I => ℝ)) := WithLp.toLp 1 (fun i => β i + θ i - y (fun j => β j) i)
  have hMap : Set.MapsTo T (typeBox θ ε) (typeBox θ ε) := by
    intro β hβ
    have hTotal : (∑ i, β i) = ∑ i, θ i := hβ.1
    constructor
    · change (∑ i, (β i + θ i - y (fun j => β j) i)) = ∑ i, θ i
      rw [sum_sub_distrib, sum_add_distrib, hTotal, hSum β hβ, add_sub_cancel_right]
    · intro i
      have hEq : β i + θ i - y (fun j => β j) i - θ i = β i - y (fun j => β j) i := by ring
      change |β i + θ i - y (fun j => β j) i - θ i| ≤ ε i
      rw [hEq]
      exact hError β hβ i
  have hBanach : ContractingWith K (hMap.restrict T (typeBox θ ε) (typeBox θ ε)) := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul (fun β γ => ?_)⟩
    change dist (T β.val) (T γ.val) ≤ (K : ℝ) * dist β.val γ.val
    rw [l1_dist, l1_dist]
    refine le_trans ?_ (hContract β.val β.property γ.val γ.property)
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    change |(β.val i + θ i - y (fun j => β.val j) i) - (γ.val i + θ i - y (fun j => γ.val j) i)| = _
    congr 1
    ring
  let initial := WithLp.toLp 1 θ
  have hInitial : initial ∈ typeBox θ ε := by
    exact ⟨rfl, fun i => by simpa [initial] using hRadius i⟩
  obtain ⟨β, hβ, hFixed, _, _⟩ := ContractingWith.exists_fixedPoint' (typeBox_closed θ ε).isComplete
    hMap hBanach hInitial (edist_ne_top _ _)
  refine ⟨β, hβ, fun i => ?_⟩
  have hEq := congrArg (fun b : PiLp 1 (fun _ : I => ℝ) => b i) hFixed.eq
  change β i + θ i - y (fun j => β j) i = β i at hEq
  linarith

end HarmoniousTrees.Compact
