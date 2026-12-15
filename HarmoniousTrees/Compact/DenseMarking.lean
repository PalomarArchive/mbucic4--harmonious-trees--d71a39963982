module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic

@[expose] public section

/-! Close a prescribed set under vertices with two marked children. -/

open Finset

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def internalMarkedChildren (parent : V → Option V) (S : Finset V) : Finset V :=
  S.filter (fun v => ∃ u ∈ S, parent v=some u)

def markedChildren (parent : V → Option V) (S : Finset V) (u : V) : Finset V :=
  S.filter (fun v => parent v=some u)

theorem exists_closed_marking (parent : V → Option V) (H : Finset V) :
    ∃ S : Finset V, H ⊆ S ∧ S.card ≤ 2*H.card ∧
      (∀ u ∉ S, (markedChildren parent S u).card ≤ 1) := by
  classical
  let admissible := (univ : Finset (Finset V)).filter
    (fun S => H ⊆ S ∧ 2*S.card ≤ 2*H.card+(internalMarkedChildren parent S).card)
  have hH : H ∈ admissible := mem_filter.mpr ⟨mem_univ _,Subset.rfl,by omega⟩
  obtain ⟨S,hS,hMax⟩ := admissible.exists_max_image card ⟨H,hH⟩
  obtain ⟨hSub,hCount⟩ := (mem_filter.mp hS).2
  have hInternal := card_le_card (filter_subset (fun v => ∃ u ∈ S, parent v=some u) S)
  refine ⟨S,hSub,by dsimp only [internalMarkedChildren] at hCount; omega,?_⟩
  intro u hu
  by_contra! h
  let next := insert u S
  let C := markedChildren parent S u
  let A := internalMarkedChildren parent S
  have hDisj : Disjoint C A := by
    refine disjoint_left.mpr (fun v hv hv' => ?_)
    obtain ⟨t,ht,he⟩ := (mem_filter.mp hv').2
    have hEq : u=t := Option.some.inj ((mem_filter.mp hv).2.symm.trans he)
    exact hu (hEq.symm ▸ ht)
  have hNew : C ∪ A ⊆ internalMarkedChildren parent next := by
    intro v hv
    rcases mem_union.mp hv with hv | hv
    · obtain ⟨hv,he⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨mem_insert_of_mem hv,⟨u,mem_insert_self _ _,he⟩⟩
    · obtain ⟨hv,t,ht,he⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨mem_insert_of_mem hv,⟨t,mem_insert_of_mem ht,he⟩⟩
  have hInc := card_le_card hNew
  rw [card_union_of_disjoint hDisj] at hInc
  have hNext : next.card = S.card+1 := card_insert_of_notMem hu
  have hh : next ∈ admissible := by
    refine mem_filter.mpr ⟨mem_univ _,fun v hv => mem_insert_of_mem (hSub hv),?_⟩
    change 1 < C.card at h
    change 2*S.card ≤ 2*H.card+A.card at hCount
    omega
  have hMax' := hMax next hh
  omega

theorem marked_exceptional_card_le (parent : V → Option V) (S : Finset V) :
    ((univ : Finset V).filter (fun u => u ∉ S ∧ (markedChildren parent S u).Nonempty)).card ≤ S.card := by
  classical
  let E := (univ : Finset V).filter (fun u => u ∉ S ∧ (markedChildren parent S u).Nonempty)
  let child (u : E) := (mem_filter.mp u.property).2.2.choose
  have hChild (u : E) : child u ∈ S ∧ parent (child u) = some u.val :=
    mem_filter.mp (mem_filter.mp u.property).2.2.choose_spec
  let f (u : E) : S := ⟨child u,(hChild u).1⟩
  have hInj : Function.Injective f := by
    intro u v he
    apply Subtype.ext
    exact Option.some.inj ((hChild u).2.symm.trans ((congrArg parent (congrArg Subtype.val he)).trans (hChild v).2))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hInj

end

end HarmoniousTrees.CompactDense
