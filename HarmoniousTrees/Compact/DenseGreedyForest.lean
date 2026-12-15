module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Initial small labels for a forest given in a parent-first order. -/

open Finset
open scoped Classical

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {A : Type*} [AddCommGroup A] [DecidableEq A]

theorem greedily_label_ordered_forest {k : ℕ} (parent : Fin k → Option (Fin k))
    (hParent : ∀ v u, parent v=some u → u<v) (C : Finset A) (hC : 2*k ≤ C.card) (hZero : 0 ∈ C) :
    ∃ f : Fin k → A, Function.Injective f ∧ (∀ v, f v ∈ C) ∧ (∀ v, v.val=0 → f v=0) ∧
      Set.InjOn (fun v => f v+f ((parent v).getD v)) {v | (parent v).isSome} := by
  let visited (i : ℕ) := (univ : Finset (Fin k)).filter (fun v => v.val < i)
  let inner (i : ℕ) := (visited i).filter (fun v => (parent v).isSome)
  let edge (f : Fin k → A) (v : Fin k) := f v+f ((parent v).getD v)
  have hCount (i : ℕ) (hi : i ≤ k) : (visited i).card ≤ i := by
    exact (card_le_card_of_injOn Fin.val (t := range i) (fun v hv => mem_range.mpr (mem_filter.mp hv).2)
      Fin.val_injective.injOn).trans_eq (card_range i)
  have hStep : ∀ i ≤ k, ∃ f : Fin k → A, Set.InjOn f (visited i : Set (Fin k)) ∧
      (∀ v ∈ visited i, f v ∈ C) ∧ (∀ v ∈ visited i, v.val=0 → f v=0) ∧
      Set.InjOn (edge f) (inner i : Set (Fin k)) := by
    intro i
    induction i with
    | zero =>
      intro _
      have hEmpty : visited 0=∅ := by ext v; simp [visited]
      refine ⟨fun _ => 0,?_,?_,?_,?_⟩ <;> simp [inner,hEmpty,Set.injOn_empty]
    | succ i ih =>
      intro hi
      obtain ⟨old,hInj,hInside,hAtZero,hEdge⟩ := ih (by omega)
      let v : Fin k := ⟨i,by omega⟩
      let p := (parent v).getD v
      let bad := (visited i).image old ∪ ((inner i).image (edge old)).image (fun z => z-old p)
      have hBad : bad.card ≤ 2*i := by
        have hVisit := hCount i (by omega)
        have hInner : (inner i).card ≤ i := (card_le_card (filter_subset _ _)).trans hVisit
        exact (card_union_le _ _).trans (add_le_add (card_image_le.trans hVisit)
          (card_image_le.trans (card_image_le.trans hInner)) |>.trans_eq (by omega))
      have hPick : ∃ x ∈ C, x ∉ bad ∧ (i=0 → x=0) := by
        by_cases h : i=0
        · have hEmpty : bad.card=0 := by omega
          exact ⟨0,hZero,by rw [card_eq_zero.mp hEmpty]; simp,fun _ => rfl⟩
        · have hSmall : bad.card<C.card := by omega
          obtain ⟨x,hx,hy⟩ := exists_mem_notMem_of_card_lt_card hSmall
          exact ⟨x,hx,hy,fun e => (h e).elim⟩
      obtain ⟨x,hx,hFresh,hRoot⟩ := hPick
      let f := Function.update old v x
      have hv : v ∉ visited i := by simp [visited,v]
      have hFix (w : Fin k) (hw : w ∈ visited i) : f w=old w :=
        Function.update_of_ne (fun he : w=v => hv (he ▸ hw)) _ _
      have hFv : f v=x := Function.update_self v x old
      have hVisited : visited (i+1)=insert v (visited i) := by
        ext w
        simp only [visited,mem_filter,mem_univ,true_and,mem_insert]
        constructor
        · intro h
          by_cases hs : w.val < i
          · exact Or.inr hs
          · exact Or.inl (Fin.ext (by change w.val=i; omega))
        · rintro (rfl | h)
          · exact Nat.lt_succ_self i
          · omega
      have hOldEdge (w : Fin k) (hw : w ∈ inner i) : edge f w=edge old w := by
        obtain ⟨hw,hs⟩ := mem_filter.mp hw
        cases hP : parent w with
        | none => simp [hP] at hs
        | some u =>
          have hUp : u.val < w.val := hParent w u hP
          have hW : w.val < i := (mem_filter.mp hw).2
          have hu : u ∈ visited i := mem_filter.mpr ⟨mem_univ _,by omega⟩
          simp only [edge,hP,Option.getD_some,hFix w hw,hFix u hu]
      have hNewEdge (hs : (parent v).isSome) : edge f v=x+old p := by
        cases hP : parent v with
        | none => simp [hP] at hs
        | some u =>
          have hUp : u.val < i := hParent v u hP
          have hu : u ∈ visited i := mem_filter.mpr ⟨mem_univ _,hUp⟩
          simp only [edge,p,hP,Option.getD_some,hFv,hFix u hu]
      have hX (w : Fin k) (hw : w ∈ visited i) : x ≠ old w := fun he =>
        hFresh (mem_union_left _ (mem_image.mpr ⟨w,hw,he.symm⟩))
      have hColour (w : Fin k) (hw : w ∈ inner i) : x+old p ≠ edge old w := fun he =>
        hFresh (mem_union_right _ (mem_image.mpr ⟨edge old w,mem_image_of_mem _ hw,(eq_sub_of_add_eq he).symm⟩))
      refine ⟨f,?_,?_,?_,?_⟩
      · intro u hu w hw he
        rw [mem_coe,hVisited] at hu hw
        rcases mem_insert.mp hu with he' | hu' <;> rcases mem_insert.mp hw with he'' | hw'
        · exact he'.trans he''.symm
        · rw [he',hFv,hFix w hw'] at he
          exact (hX w hw' he).elim
        · rw [he'',hFv,hFix u hu'] at he
          exact (hX u hu' he.symm).elim
        · rw [hFix u hu',hFix w hw'] at he
          exact hInj hu' hw' he
      · intro w hw
        rw [hVisited] at hw
        rcases mem_insert.mp hw with rfl | hw
        · rwa [hFv]
        · rw [hFix w hw]
          exact hInside w hw
      · intro w hw hz
        rw [hVisited] at hw
        rcases mem_insert.mp hw with he | hw
        · have h : i=0 := by change v.val=0; rwa [← he]
          rw [he,hFv]
          exact hRoot h
        · rw [hFix w hw]
          exact hAtZero w hw hz
      · intro u hu w hw he
        obtain ⟨hu,huP⟩ := mem_filter.mp hu
        obtain ⟨hw,hwP⟩ := mem_filter.mp hw
        rw [hVisited] at hu hw
        rcases mem_insert.mp hu with he' | hu' <;> rcases mem_insert.mp hw with he'' | hw'
        · exact he'.trans he''.symm
        · have hwI : w ∈ inner i := mem_filter.mpr ⟨hw',hwP⟩
          rw [he',hNewEdge (he' ▸ huP),hOldEdge w hwI] at he
          exact (hColour w hwI he).elim
        · have huI : u ∈ inner i := mem_filter.mpr ⟨hu',huP⟩
          rw [he'',hNewEdge (he'' ▸ hwP),hOldEdge u huI] at he
          exact (hColour u huI he.symm).elim
        · have huI : u ∈ inner i := mem_filter.mpr ⟨hu',huP⟩
          have hwI : w ∈ inner i := mem_filter.mpr ⟨hw',hwP⟩
          rw [hOldEdge u huI,hOldEdge w hwI] at he
          exact hEdge huI hwI he
  obtain ⟨f,hInj,hC,hZero,hEdge⟩ := hStep k le_rfl
  have hAll (v : Fin k) : v ∈ visited k := mem_filter.mpr ⟨mem_univ _,v.isLt⟩
  exact ⟨f,fun u v h => hInj (hAll u) (hAll v) h,fun v => hC v (hAll v),
    fun v => hZero v (hAll v),fun u hu v hv he => hEdge (mem_filter.mpr ⟨hAll u,hu⟩) (mem_filter.mpr ⟨hAll v,hv⟩) he⟩

end

end HarmoniousTrees.CompactDense
