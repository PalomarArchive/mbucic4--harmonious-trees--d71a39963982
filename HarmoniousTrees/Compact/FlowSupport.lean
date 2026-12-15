module

public import HarmoniousTrees.Compact.LiveWeights
public import HarmoniousTrees.Compact.MarginFlow

@[expose] public section

/-! Live-edge support of both the initial weights and the path corrections. -/

namespace HarmoniousTrees.Compact

open Finset CycleTrades DenseExact
open scoped BigOperators

variable {G I R C : Type*} [AddCommGroup G] [DecidableEq G] [Fintype I] [DecidableEq I]

def isLiveEdge (rows columns : Finset G) : Edge I G → Prop
  | .positive _ x y | .negative _ x y => x ∈ rows ∧ y ∈ columns

omit [Fintype I] in
theorem edgeContribution_zero_off_live
    (rows columns : Finset G) (shift : I → G) (e : Edge I G)
    (he : e.valid shift) (hLive : isLiveEdge rows columns e) {i : I} {x : G}
    (hx : x ∉ liveShiftRows rows columns (shift i)) : edgeContribution i x e = 0 := by
  have hNot (j : I) (r c : G) (hEdge : r + shift j = c) (hBoth : r ∈ rows ∧ c ∈ columns) :
      ¬ (j = i ∧ r = x) := by
    rintro ⟨rfl, rfl⟩
    apply hx
    exact mem_inter.mpr ⟨hBoth.1, mem_image.mpr ⟨c, hBoth.2, by rw [← hEdge, add_sub_cancel_right]⟩⟩
  cases e with
  | positive j r c => exact ite_eq_right (hNot j r c he hLive)
  | negative j r c => exact ite_eq_right (hNot j r c he hLive)

omit [Fintype I] in
theorem pathLoad_zero_off_live (rows columns : Finset G) (shift : I → G)
    (path : List (Edge I G)) (hLegal : ∀ e ∈ path, e.valid shift)
    (hLive : ∀ e ∈ path, isLiveEdge rows columns e) {i : I} {x : G}
    (hx : x ∉ liveShiftRows rows columns (shift i)) : pathLoad path i x = 0 := by
  induction path with
  | nil => rfl
  | cons e rest ih =>
    have hEdge := edgeContribution_zero_off_live rows columns shift e (hLegal e (List.mem_cons_self ..))
      (hLive e (List.mem_cons_self ..)) hx
    change |edgeContribution i x e| + pathLoad rest i x = 0
    rw [hEdge, abs_zero, zero_add]
    exact ih (fun e he => hLegal e (List.mem_cons_of_mem _ he)) (fun e he => hLive e (List.mem_cons_of_mem _ he))

variable [Fintype R] [Fintype C] {shift : I → G} {row : R → G} {col : C → G}
variable {Sample : Sum R C → Type*} [∀ z, Fintype (Sample z)]

omit [Fintype I] in
theorem MarginPathFamily.meanLoad_zero_off_live (P : MarginPathFamily shift row col Sample)
    (rows columns : Finset G) (hLive : ∀ z s e, e ∈ P.path z s → isLiveEdge rows columns e)
    (z : Sum R C) {i : I} {x : G} (hx : x ∉ liveShiftRows rows columns (shift i)) :
    P.meanLoad z i x = 0 := by
  unfold MarginPathFamily.meanLoad
  have hPath (p : Sample z) :=
    pathLoad_zero_off_live rows columns shift (P.path z p) (P.valid z p) (hLive z p) hx
  simp_rw [hPath, FiniteLaw.expect_const]

omit [Fintype I] in
theorem MarginPathFamily.correction_zero_off_live (P : MarginPathFamily shift row col Sample)
    (rows columns : Finset G) (hLive : ∀ z s e, e ∈ P.path z s → isLiveEdge rows columns e)
    (f : R → ℝ) (g : C → ℝ) {i : I} {x : G} (hx : x ∉ liveShiftRows rows columns (shift i)) :
    P.correction f g i x = 0 := by
  have hLoad (z : Sum R C) : P.meanLoad z i x = 0 := P.meanLoad_zero_off_live rows columns hLive z hx
  have h := P.abs_correction_le f g i x
  simp only [hLoad, mul_zero, sum_const_zero, add_zero] at h
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

end HarmoniousTrees.Compact
