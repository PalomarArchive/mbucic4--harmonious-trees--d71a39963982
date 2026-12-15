module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

@[expose] public section

/-! Allocate retained positions to ordered stars, with a bound on the total number of gaps. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {G I : Type*} [DecidableEq G] [DecidableEq I] [Fintype I]

def positionsFor (positions : Finset G) (owner : G → I) (i : I) : Finset G :=
  positions.filter (fun x => owner x=i)

theorem allocate_retained_star_positions (retained forbidden : Finset G) (owner : G → I)
    (quota : I → ℕ) :
    ∃ part : I → Finset G,
      (∀ i, part i ⊆ positionsFor (retained \ forbidden) owner i ∧ (part i).card ≤ quota i) ∧
      (∀ i j, i ≠ j → Disjoint (part i) (part j)) ∧
      (∑ i, (quota i-(part i).card)) ≤
        (∑ i, (quota i-(positionsFor retained owner i).card))+forbidden.card := by
  classical
  let room (i : I) := positionsFor (retained \ forbidden) owner i
  let old (i : I) := positionsFor retained owner i
  have hAlloc (i : I) : ∃ P : Finset G, P ⊆ room i ∧ P.card=min (room i).card (quota i) :=
    exists_subset_card_eq (min_le_left _ _)
  choose part hSub hCount using hAlloc
  have hCut (i : I) : room i = old i \ forbidden := by
    ext x
    simp only [room,old,positionsFor,mem_filter,mem_sdiff]
    tauto
  have hChange (i : I) : (old i).card ≤ (room i).card + (old i ∩ forbidden).card := by
    rw [hCut,card_sdiff_add_card_inter]
  have hLost : (∑ i, (old i ∩ forbidden).card) ≤ forbidden.card := by
    have hAt (i : I) : old i ∩ forbidden = (retained ∩ forbidden).filter (fun x => owner x=i) := by
      ext x
      simp only [old,positionsFor,mem_inter,mem_filter]
      tauto
    simp_rw [hAt,card_eq_sum_ones,sum_filter]
    rw [sum_comm]
    simpa using card_le_card (inter_subset_right : retained ∩ forbidden ⊆ forbidden)
  refine ⟨part,fun i => ⟨hSub i,(hCount i).trans_le (min_le_right _ _)⟩,fun i j hne => ?_,?_⟩
  · refine disjoint_left.mpr (fun x hxi hxj => ?_)
    have hi := (mem_filter.mp (hSub i hxi)).2
    have hj := (mem_filter.mp (hSub j hxj)).2
    exact hne (hi.symm.trans hj)
  · calc
      _ ≤ ∑ i, ((quota i-(old i).card)+(old i ∩ forbidden).card) := by
        apply sum_le_sum
        intro i _
        have hA := hChange i
        rw [hCount i]
        omega
      _ = (∑ i, (quota i-(old i).card))+(∑ i, (old i ∩ forbidden).card) := by
        rw [sum_add_distrib]
      _ ≤ _ := Nat.add_le_add_left hLost _

end

end HarmoniousTrees.CompactDense
