module

public import HarmoniousTrees.Compact.DensePathFillRepair
public import HarmoniousTrees.Compact.DensePathCharges

@[expose] public section

/-! Enumerate the chosen exceptional pairs without changing their total charge. -/

open Finset
open scoped Classical BigOperators

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {n : ℕ} [NeZero n]

private theorem nodup_of_card_length (l : List (ZMod n)) (h : l.toFinset.card = l.length) :
    l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.toFinset_cons,List.length_cons] at h
    have ha : a ∉ l.toFinset := by
      intro he
      rw [insert_eq_of_mem he] at h
      have hc := List.toFinset_card_le (l := l)
      omega
    rw [card_insert_of_notMem ha] at h
    exact List.nodup_cons.mpr ⟨fun he => ha (List.mem_toFinset.mpr he),ih (by omega)⟩

theorem exists_dense_path_charge_list (hn : 20<n) (W : Finset (ZMod n)) (hW : W.Nonempty)
    (hEven : W.card%2=0) (σ : ZMod n) (hSum : 2 • σ = (∑ w ∈ W,w)-(W.card : ZMod n)) :
    ∃ qs : List (PathCharge n), (pathChargeColours qs).toFinset = W ∧
      (pathChargeColours qs).Nodup ∧ 2*qs.length=W.card ∧ (qs.map PathCharge.amount).sum=σ := by
  obtain ⟨I,hI,pair,charge,hEnds,hCost⟩ := exists_balanced_dense_path_charges hn W hW hEven σ hSum
  letI := hI
  let qs := (univ : Finset I).toList.map charge
  have hCount : 2*qs.length = W.card := by
    simpa [qs,mul_comm] using Fintype.card_congr pair
  have hSet : (pathChargeColours qs).toFinset = W := by
    ext z
    simp only [List.mem_toFinset,pathChargeColours,List.mem_flatMap,qs,List.mem_map,
      Finset.mem_toList,mem_univ,true_and,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro ⟨q,⟨i,rfl⟩,h⟩
      rw [(hEnds i).1,(hEnds i).2] at h
      rcases h with rfl | rfl <;> exact Subtype.property _
    · intro hz
      obtain ⟨⟨i,b⟩,he⟩ := pair.surjective ⟨z,hz⟩
      refine ⟨charge i,⟨i,rfl⟩,?_⟩
      cases b
      · exact .inl ((congrArg Subtype.val he).symm.trans (hEnds i).1.symm)
      · exact .inr ((congrArg Subtype.val he).symm.trans (hEnds i).2.symm)
  have hLen (l : List (PathCharge n)) : (pathChargeColours l).length = 2*l.length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      change (a.first::a.last::pathChargeColours l).length = 2*(a::l).length
      simp only [List.length_cons]; omega
  refine ⟨qs,hSet,nodup_of_card_length _ (by rw [hSet,hLen,hCount]),hCount,?_⟩
  unfold qs
  rw [List.map_map,Finset.sum_map_toList]
  exact hCost

end
end HarmoniousTrees.CompactDense
