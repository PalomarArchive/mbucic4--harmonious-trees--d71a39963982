module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Finset
public import Mathlib.Tactic

@[expose] public section

/-! Pair the unused opposite copies after selecting a formally balanced
sublist of the digit relations. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {O A : Type*} [DecidableEq O] [DecidableEq A]

structure OppositePairing (P N : Finset O) (symbol : O → A) where
  swap : P ≃ N
  same_symbol : ∀ p : P, symbol (swap p : O) = symbol (p : O)

private def fiberFilterEquiv (P : Finset O) (symbol : O → A) (a : A) :
    {p : P // symbol (p : O) = a} ≃ (P.filter (fun p => symbol p=a) : Finset O) where
  toFun p := ⟨p.val.val,mem_filter.mpr ⟨p.val.property,p.property⟩⟩
  invFun p := ⟨⟨p.val,(mem_filter.mp p.property).1⟩,(mem_filter.mp p.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem equal_fibres_have_opposite_pairing (P N : Finset O) (symbol : O → A)
    (hCard : ∀ a, (P.filter (fun p => symbol p=a)).card = (N.filter (fun p => symbol p=a)).card) :
    Nonempty (OppositePairing P N symbol) := by
  let f (u : P) := symbol (u : O)
  let g (v : N) := symbol (v : O)
  have hSize (a : A) : Fintype.card {p : P // f p=a} = Fintype.card {p : N // g p=a} := by
    rw [Fintype.card_congr (fiberFilterEquiv P symbol a), Fintype.card_congr (fiberFilterEquiv N symbol a)]
    simpa only [Fintype.card_coe] using hCard a
  let fibre (a : A) : {p : P // f p=a} ≃ {p : N // g p=a} :=
    Fintype.equivOfCardEq (hSize a)
  let swap : P ≃ N := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight fibre).trans (Equiv.sigmaFiberEquiv g))
  refine ⟨⟨swap, fun p => ?_⟩⟩
  exact (fibre (f p) ⟨p,rfl⟩).property

def positiveUsed (selected : Finset O) (positive : O → Bool) : Finset O :=
  selected.filter (fun o => positive o = true)

def negativeUsed (selected : Finset O) (positive : O → Bool) : Finset O :=
  selected.filter (fun o => positive o = false)

/-- The available positive and negative copies admit a same-symbol pairing
once the selected relations have cancelled each auxiliary symbol. -/
theorem pair_unused_copies (occurrences selected : Finset O) (hSub : selected ⊆ occurrences)
    (symbol : O → A) (positive : O → Bool)
    (hCancel : ∀ a, (∑ o ∈ selected.filter (fun o => symbol o=a),
      if positive o then (1 : ℤ) else -1) = 0) :
    Nonempty (OppositePairing (occurrences \ positiveUsed selected positive)
      (occurrences \ negativeUsed selected positive) symbol) := by
  apply equal_fibres_have_opposite_pairing
  intro a
  let fibreAll := occurrences.filter (fun o => symbol o=a)
  let Y := (positiveUsed selected positive).filter (fun o => symbol o=a)
  let N := (negativeUsed selected positive).filter (fun o => symbol o=a)
  have hY : Y ⊆ fibreAll := fun o ho =>
    mem_filter.mpr ⟨hSub (mem_filter.mp (mem_filter.mp ho).1).1,(mem_filter.mp ho).2⟩
  have hN : N ⊆ fibreAll := fun o ho =>
    mem_filter.mpr ⟨hSub (mem_filter.mp (mem_filter.mp ho).1).1,(mem_filter.mp ho).2⟩
  have hCount : Y.card = N.card := by
    have hZ := hCancel a
    have hEq (o : O) : (if positive o then (1 : ℤ) else -1) =
        (if positive o = true then 1 else 0) - (if positive o = false then 1 else 0) := by
      cases positive o <;> simp
    simp only [hEq, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hZ
    rw [filter_comm (p := (symbol · = a)) (q := (positive · = true)) selected,
      filter_comm (p := (symbol · = a)) (q := (positive · = false)) selected] at hZ
    change (Y.card : ℤ)-N.card = 0 at hZ
    exact_mod_cast sub_eq_zero.mp hZ
  have hFilterDiff (Q : Finset O) :
      (occurrences \ Q).filter (fun p => symbol p=a) =
        fibreAll \ (Q.filter (fun p => symbol p=a)) := by
    ext o
    simp only [mem_filter,mem_sdiff,fibreAll]
    tauto
  rw [hFilterDiff, hFilterDiff, card_sdiff_of_subset hY, card_sdiff_of_subset hN, hCount]

end

end HarmoniousTrees.CompactDense
