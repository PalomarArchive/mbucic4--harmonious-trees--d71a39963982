module

public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
The pair selection when the second zero is put at `p` in the rooted integer
labelling (manuscript lines 4285–4298).
-/

namespace HarmoniousTrees

variable {V : Type*} [DecidableEq V]

structure ChildPairs (left right : Finset V) (internal : V → Prop) where
  leftFirst : V
  leftSecond : V
  rightFirst : V
  rightSecond : V
  leftFirst_mem : leftFirst ∈ left
  leftSecond_mem : leftSecond ∈ left
  rightFirst_mem : rightFirst ∈ right
  rightSecond_mem : rightSecond ∈ right
  left_distinct : leftFirst ≠ leftSecond
  right_distinct : rightFirst ≠ rightSecond
  first_nontrivial : internal leftFirst ∨ internal rightFirst
  second_nontrivial : internal leftSecond ∨ internal rightSecond

def ChildPairs.HasStrictWitness {left right : Finset V} {internal : V → Prop}
    (pairs : ChildPairs left right internal) : Prop :=
  (internal pairs.leftFirst ∧ internal pairs.rightFirst) ∨
  (internal pairs.leftSecond ∧ internal pairs.rightSecond) ∨
  (∃ u ∈ left, u ≠ pairs.leftFirst ∧ u ≠ pairs.leftSecond) ∨
  (∃ u ∈ right, u ≠ pairs.rightFirst ∧ u ≠ pairs.rightSecond)

private theorem exists_other {S : Finset V} {x : V} (h : 2 ≤ S.card) :
    ∃ y ∈ S, y ≠ x := by
  obtain ⟨y, hy, hne⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {x}) (t := S) (by simp <;> omega)
  exact ⟨y, hy, by simpa using hne⟩

private theorem exists_unused {S : Finset V} {x y : V} (hxy : x ≠ y) (h : 2 < S.card) :
    ∃ z ∈ S, z ≠ x ∧ z ≠ y := by
  obtain ⟨z, hz, hne⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {x, y}) (t := S) (by simpa [hxy] using h)
  exact ⟨z, hz, by simpa using hne⟩

/-- Outside the two-by-two exception, two valid cross-parent groups can have a strict witness. -/
theorem exists_two_child_pairs (left right : Finset V) (internal : V → Prop) [DecidablePred internal]
    (hLeft : 2 ≤ left.card) (hRight : 2 ≤ right.card)
    (hNonleafLeft : ∃ u ∈ left, internal u) (hNonleafRight : ∃ v ∈ right, internal v) :
    ∃ pair : ChildPairs left right internal,
      (2 < left.card ∨ 2 < right.card ∨ 1 < (left.filter internal).card ∨
        1 < (right.filter internal).card) → pair.HasStrictWitness := by
  obtain ⟨u, hu, hU⟩ := hNonleafLeft
  obtain ⟨v, hv, hV⟩ := hNonleafRight
  obtain ⟨u', hu', huu'⟩ := exists_other (x := u) hLeft
  obtain ⟨v', hv', hvv'⟩ := exists_other (x := v) hRight
  by_cases hL : 1 < (left.filter internal).card
  · obtain ⟨u₂, hu₂, hNe⟩ := exists_other (x := u) (S := left.filter internal) hL
    obtain ⟨hu₂, hU₂⟩ := Finset.mem_filter.mp hu₂
    exact ⟨⟨u, u₂, v, v', hu, hu₂, hv, hv', hNe.symm, hvv'.symm, Or.inl hU, Or.inl hU₂⟩,
      fun _ => Or.inl ⟨hU, hV⟩⟩
  by_cases hR : 1 < (right.filter internal).card
  · obtain ⟨v₂, hv₂, hNe⟩ := exists_other (x := v) (S := right.filter internal) hR
    obtain ⟨hv₂, hV₂⟩ := Finset.mem_filter.mp hv₂
    exact ⟨⟨u, u', v, v₂, hu, hu', hv, hv₂, huu'.symm, hNe.symm, Or.inl hU, Or.inr hV₂⟩,
      fun _ => Or.inl ⟨hU, hV⟩⟩
  refine ⟨⟨u, u', v', v, hu, hu', hv', hv, huu'.symm, hvv', Or.inl hU, Or.inr hV⟩, ?_⟩
  rintro (h | h | h | h)
  · exact Or.inr (Or.inr (Or.inl (exists_unused huu'.symm h)))
  · exact Or.inr (Or.inr (Or.inr (exists_unused hvv' h)))
  · exact (hL h).elim
  · exact (hR h).elim

end HarmoniousTrees
