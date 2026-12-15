module

public import HarmoniousTrees.Compact.ReturnRequests
public import HarmoniousTrees.Compact.LeafRoutes

@[expose] public section

/-! Immediate returns use the leaf matched to a core arrow. Two matched leaves
give a pair of opposite parent shifts for the terminal cycles. -/

namespace HarmoniousTrees.Compact.MatchedChildren

variable {Core Leaf : Type*}

def coreArrowShift (arrow : Core → ℤ × ℤ) (c : Core) : ℤ := (arrow c).2 - (arrow c).1

def immediateRoutes (arrow : Core → ℤ × ℤ) : MatchedChildren Core Leaf → List LeafRoute
  | .coreLeaf c _ => [LeafRoute.direct (arrow c).2 (arrow c).1]
  | .leafCore _ c => [LeafRoute.direct (arrow c).2 (arrow c).1]
  | _ => []

theorem immediateRoutes_shifts (arrow : Core → ℤ × ℤ) (label : Leaf → ℤ) (p : MatchedChildren Core Leaf)
    (hOpposite : Sum.elim (coreArrowShift arrow) label p.left + Sum.elim (coreArrowShift arrow) label p.right = 0) :
    ((p.immediateRoutes arrow).flatMap LeafRoute.arrows |>.map (fun a => a.2 - a.1)) =
      p.directLeaves.map label := by
  cases p with
  | coreCore _ _ => rfl
  | leafLeaf _ _ => rfl
  | coreLeaf c l =>
    change coreArrowShift arrow c + label l = 0 at hOpposite
    have h : (arrow c).1 - (arrow c).2 = label l := by unfold coreArrowShift at hOpposite; omega
    simp [immediateRoutes, directLeaves, h]
  | leafCore l c =>
    change label l + coreArrowShift arrow c = 0 at hOpposite
    have h : (arrow c).1 - (arrow c).2 = label l := by unfold coreArrowShift at hOpposite; omega
    simp [immediateRoutes, directLeaves, h]

theorem immediateRoutes_endpoints (arrow : Core → ℤ × ℤ) (p : MatchedChildren Core Leaf) :
    (p.immediateRoutes arrow).map LeafRoute.source = (CoreReturnRequest.immediate p).map (Prod.snd ∘ arrow) ∧
      (p.immediateRoutes arrow).map LeafRoute.target = (CoreReturnRequest.immediate p).map (Prod.fst ∘ arrow) := by
  cases p <;> exact ⟨rfl, rfl⟩

theorem cycleLeaves_shifts (arrow : Core → ℤ × ℤ) (label : Leaf → ℤ) (p : MatchedChildren Core Leaf)
    (hOpposite : Sum.elim (coreArrowShift arrow) label p.left + Sum.elim (coreArrowShift arrow) label p.right = 0)
    (hNonzero : ∀ w ∈ p.cycleLeaves, label w ≠ 0) :
    ∃ magnitude : List ℤ, (∀ x ∈ magnitude, 0 < x) ∧
      (p.cycleLeaves.map label).Perm (magnitude.flatMap (fun a => [a, -a])) := by
  cases p with
  | coreCore _ _ => exact ⟨[], by simp, .nil⟩
  | coreLeaf _ _ => exact ⟨[], by simp, .nil⟩
  | leafCore _ _ => exact ⟨[], by simp, .nil⟩
  | leafLeaf l r =>
    have hL : label l ≠ 0 := hNonzero l (List.mem_cons_self ..)
    change label l + label r = 0 at hOpposite
    by_cases hp : 0 < label l
    · refine ⟨[label l], by simp [hp], ?_⟩
      have hr : label r = -label l := by omega
      simp [cycleLeaves, hr]
    · have hr : 0 < label r := by omega
      refine ⟨[label r], by simp [hr], ?_⟩
      have hl : -label r = label l := by omega
      simpa [cycleLeaves, hl] using List.Perm.swap (label r) (label l) []

theorem all_cycleLeaves_shifts (arrow : Core → ℤ × ℤ) (label : Leaf → ℤ) (matched : List (MatchedChildren Core Leaf))
    (maximum : ℤ)
    (hOpposite : ∀ p ∈ matched, Sum.elim (coreArrowShift arrow) label p.left + Sum.elim (coreArrowShift arrow) label p.right = 0)
    (hLabel : ∀ w ∈ matched.flatMap cycleLeaves, label w ≠ 0 ∧ label w ≤ maximum) :
    ∃ pairs : List ℤ, (∀ a ∈ pairs, 0 < a ∧ a ≤ maximum) ∧
      ((matched.flatMap cycleLeaves).map label).Perm (pairs.flatMap (fun a => [a, -a])) := by
  induction matched with
  | nil => exact ⟨[], by simp, .nil⟩
  | cons p ms ih =>
    have hFirst (w) (hw : w ∈ p.cycleLeaves) := hLabel w (List.mem_flatMap.mpr ⟨p, List.mem_cons_self .., hw⟩)
    obtain ⟨head, hHead, hPerm⟩ := cycleLeaves_shifts arrow label p (hOpposite p (List.mem_cons_self ..))
      (fun w hw => (hFirst w hw).1)
    obtain ⟨tail, hTail, hRest⟩ := ih (fun x hx => hOpposite x (List.mem_cons_of_mem _ hx))
      (fun w hw => by obtain ⟨m, hm, hw⟩ := List.mem_flatMap.mp hw; exact hLabel w (List.mem_flatMap.mpr ⟨m, List.mem_cons_of_mem _ hm, hw⟩))
    refine ⟨head ++ tail, ?_, ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · have hIn : a ∈ head.flatMap (fun a => [a, -a]) := List.mem_flatMap.mpr ⟨a, ha, List.mem_cons_self ..⟩
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (hPerm.mem_iff.mpr hIn)
        exact ⟨hHead _ ha, (hFirst w hw).2⟩
      · exact hTail a ha
    · simp only [List.flatMap_cons, List.map_append, List.flatMap_append]
      exact hPerm.append hRest

end HarmoniousTrees.Compact.MatchedChildren
