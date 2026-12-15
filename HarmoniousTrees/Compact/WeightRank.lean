module

public import HarmoniousTrees.Compact.GroupOwnership
public import HarmoniousTrees.Compact.ChildWeights

@[expose] public section

/-! Enumerate the nonhub core vertices in decreasing order of their total
child counts, assigning ranks from one through the nonhub core size. -/

namespace HarmoniousTrees.Compact

open GroupedRankPairs

def finEquivRank (I : ℕ) : Fin I ≃ Rank I where
  toFun i := ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by have := i.isLt; omega⟩⟩
  invFun r := ⟨r.val - 1, by have := Finset.mem_Icc.mp r.property; omega⟩
  left_inv i := Fin.ext (by simp)
  right_inv r := by
    apply Subtype.ext
    change r.val - 1 + 1 = r.val
    have hr := (Finset.mem_Icc.mp r.property).1
    omega

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {g : V}

theorem exists_nonhub_weight_rank (hubs : Finset V) (weight : V → ℕ) {I : ℕ}
    (hCount : Fintype.card {v : V // v ∉ hubs} = I) :
    ∃ rank : {v : V // v ∉ hubs} ≃ Rank I,
      ∀ u v : {v : V // v ∉ hubs}, (rank u).val ≤ (rank v).val → weight v.val ≤ weight u.val := by
  classical
  let nonhub := {v : V // v ∉ hubs}
  let maximum := (Finset.univ : Finset V).sup weight
  let key (v : nonhub) := maximum - weight v.val
  let order := RootedOrientation.increasingEnumeration key
  let newRank := order.symm.trans ((finCongr hCount).trans (finEquivRank I))
  refine ⟨newRank, fun u v he => ?_⟩
  have hRank : order.symm u ≤ order.symm v := by
    change (order.symm u).val + 1 ≤ (order.symm v).val + 1 at he
    change (order.symm u).val ≤ (order.symm v).val
    omega
  have hOrder := RootedOrientation.increasingEnumeration_monotone key hRank
  have hu : weight u.val ≤ maximum := Finset.le_sup (f := weight) (Finset.mem_univ _)
  have hv : weight v.val ≤ maximum := Finset.le_sup (f := weight) (Finset.mem_univ _)
  change maximum - weight (order (order.symm u)).val ≤ maximum - weight (order (order.symm v)).val at hOrder
  rw [order.apply_symm_apply, order.apply_symm_apply] at hOrder
  omega

theorem core_children_card_le_degree (O : RootedOrientation G g) (v : V) :
    (children O v).card ≤ G.degree v := by
  classical
  let into (w : children O v) : G.neighborSet v :=
    ⟨w.val.val, by
      have h : O.parent w.val = v := (Finset.mem_filter.mp w.property).2
      let child : V := w.val.val
      exact Eq.mp (congrArg (fun p : V => G.Adj p child) h) (O.adjacent w.val).symm⟩
  have hInj : Function.Injective into := fun _ _ he =>
    Subtype.ext (Subtype.ext (congrArg (fun w : G.neighborSet v => w.val) he))
  simpa only [Fintype.card_coe, SimpleGraph.card_neighborSet_eq_degree] using Fintype.card_le_of_injective into hInj

theorem marked_magnitude_from_rank {I B K r : ℕ} (hB : 0 < B) (hRank : I / B < r) {value : ℤ}
    (hMagnitude : value ≤ (13 * (K * I) : ℕ)) : value ≤ (13 * K * B * r : ℕ) := by
  have hI : I < r * B := (Nat.div_lt_iff_lt_mul hB).mp hRank
  refine hMagnitude.trans (Int.ofNat_le.mpr ?_)
  calc
    _ = (13 * K) * I := by ring
    _ ≤ (13 * K) * (r * B) := Nat.mul_le_mul_left _ hI.le
    _ = _ := by ring

end HarmoniousTrees.Compact
