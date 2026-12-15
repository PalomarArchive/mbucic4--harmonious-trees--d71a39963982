module

public import HarmoniousTrees.Main

@[expose] public section

namespace HarmoniousTrees

variable {V : Type*}

/-- Restore deleted leaves using positive labels greater than every core label. -/
theorem restoreIntegerLeavesAtRoot [Finite V] {G : SimpleGraph V} (S : Set V)
    (root : (Sᶜ : Set V)) (hLeaves : ∀ v ∈ S, IsLeafAt G v root.val)
    (old : (Sᶜ : Set V) → ℤ)
    (hOldLabel : IsRootedIntegerLabelling (G.induce Sᶜ) root old) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G root.val label ∧
      (∀ v : (Sᶜ : Set V), label v.val = old v) ∧
      (∀ v : S, 0 < label v.val) ∧
      ∀ (v : (Sᶜ : Set V)) (w : S), old v < label w.val := by
  classical
  obtain ⟨hOldRoot, hOldCollision, hOldZeros, hOldDistinct, hOldCovered⟩ := hOldLabel
  let : Fintype (Sᶜ : Set V) := Fintype.ofFinite _
  let : Fintype S := Fintype.ofFinite _
  let bound := (Finset.univ : Finset (Sᶜ : Set V)).sup (fun v => (old v).natAbs)
  let rank := Fintype.equivFin S
  let fresh (v : S) : ℤ := (bound : ℤ) + 1 + ((rank v).val : ℤ)
  have hFreshPositive (v : S) : 0 < fresh v := by
    dsimp [fresh]
    positivity
  have hFreshAbove (u : (Sᶜ : Set V)) (v : S) : old u < fresh v := by
    have hNat : (old u).natAbs ≤ bound :=
      Finset.le_sup (f := fun w => (old w).natAbs) (Finset.mem_univ u)
    have hBound : old u ≤ (bound : ℤ) := by omega
    dsimp [fresh]
    omega
  have hFreshInj : Function.Injective fresh := by
    intro u v h
    apply rank.injective
    apply Fin.ext
    dsimp [fresh] at h
    omega
  let label (v : V) : ℤ := if h : v ∈ S then fresh ⟨v, h⟩ else old ⟨v, h⟩
  have hOld (v : (Sᶜ : Set V)) : label v.val = old v := by
    have hv : v.val ∉ S := v.property
    simp [label, hv]
  have hNew (v : S) : label v.val = fresh v := by simp [label, v.property]
  have hSeparated (u : (Sᶜ : Set V)) (v : S) : label u.val < label v.val := by
    rw [hOld, hNew]
    exact hFreshAbove u v
  have hRoot : label root.val = 0 := (hOld root).trans hOldRoot
  have incident {a b : V} (hab : G.Adj a b) (h : a ∈ S ∨ b ∈ S) :
      ∃ v : S, s(a, b) = s(v.val, root.val) ∧ label a + label b = fresh v := by
    rcases h with ha | hb
    · obtain rfl := (hLeaves a ha).2 b hab
      refine ⟨⟨a, ha⟩, rfl, ?_⟩
      rw [hRoot, add_zero, hNew ⟨a, ha⟩]
    · obtain rfl := (hLeaves b hb).2 a hab.symm
      refine ⟨⟨b, hb⟩, Sym2.eq_swap, ?_⟩
      rw [hRoot, zero_add, hNew ⟨b, hb⟩]
  have oldColour {a b : V} (hab : G.Adj a b) (ha : a ∉ S) (hb : b ∉ S) :
      ∃ v : (Sᶜ : Set V), old v = label a + label b := by
    have he : s(⟨a, ha⟩, ⟨b, hb⟩) ∈ (G.induce Sᶜ).edgeSet := hab
    obtain ⟨v, hv⟩ := hOldCovered he
    exact ⟨v, by simpa only [edgeSum_mk, hOld ⟨a, ha⟩, hOld ⟨b, hb⟩] using hv⟩
  have avoids {a b : V} (hab : G.Adj a b) (ha : a ∉ S) (hb : b ∉ S) (v : S) :
      label a + label b ≠ fresh v := by
    obtain ⟨u, hu⟩ := oldColour hab ha hb
    rw [← hu]
    exact (hFreshAbove u v).ne
  refine ⟨label, ⟨hRoot, ?_, ?_, ?_, ?_⟩, hOld, ?_, ?_⟩
  · intro u v he
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · left
      exact congrArg Subtype.val (hFreshInj (by simpa only [hNew ⟨u, hu⟩, hNew ⟨v, hv⟩] using he))
    · exact ((hSeparated ⟨v, hv⟩ ⟨u, hu⟩).ne he.symm).elim
    · exact ((hSeparated ⟨u, hu⟩ ⟨v, hv⟩).ne he).elim
    · have heOld : old ⟨u, hu⟩ = old ⟨v, hv⟩ := by
        simpa only [hOld ⟨u, hu⟩, hOld ⟨v, hv⟩] using he
      rcases hOldCollision ⟨u, hu⟩ ⟨v, hv⟩ heOld with h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr ((hOld ⟨u, hu⟩).trans h)
  · intro u v hur hvr huZero hvZero
    have hu : u ∉ S := by
      intro hu
      exact (hFreshPositive ⟨u, hu⟩).ne' ((hNew ⟨u, hu⟩).symm.trans huZero)
    have hv : v ∉ S := by
      intro hv
      exact (hFreshPositive ⟨v, hv⟩).ne' ((hNew ⟨v, hv⟩).symm.trans hvZero)
    exact congrArg Subtype.val (hOldZeros ⟨u, hu⟩ ⟨v, hv⟩
      (fun h => hur (congrArg Subtype.val h)) (fun h => hvr (congrArg Subtype.val h))
      ((hOld ⟨u, hu⟩).symm.trans huZero) ((hOld ⟨v, hv⟩).symm.trans hvZero))
  · apply (hasDistinctEdgeSums_iff G label).2
    intro a b c d hab hcd hEq
    by_cases hAB : a ∈ S ∨ b ∈ S
    · obtain ⟨u, hu, hcu⟩ := incident hab hAB
      by_cases hCD : c ∈ S ∨ d ∈ S
      · obtain ⟨v, hv, hcv⟩ := incident hcd hCD
        obtain rfl : u = v := hFreshInj (hcu.symm.trans (hEq.trans hcv))
        exact hu.trans hv.symm
      · push Not at hCD
        exact (avoids hcd hCD.1 hCD.2 u (hEq.symm.trans hcu)).elim
    · push Not at hAB
      by_cases hCD : c ∈ S ∨ d ∈ S
      · obtain ⟨v, _, hcv⟩ := incident hcd hCD
        exact (avoids hab hAB.1 hAB.2 v (hEq.trans hcv)).elim
      · push Not at hCD
        have hab' : (G.induce Sᶜ).Adj ⟨a, hAB.1⟩ ⟨b, hAB.2⟩ := hab
        have hcd' : (G.induce Sᶜ).Adj ⟨c, hCD.1⟩ ⟨d, hCD.2⟩ := hcd
        simp only [hOld ⟨a, hAB.1⟩, hOld ⟨b, hAB.2⟩, hOld ⟨c, hCD.1⟩,
          hOld ⟨d, hCD.2⟩] at hEq
        exact congrArg (Sym2.map Subtype.val)
          ((hasDistinctEdgeSums_iff _ _).mp hOldDistinct hab' hcd' hEq)
  · intro edge hEdge
    induction edge using Sym2.inductionOn with
    | _ a b =>
      have hab : G.Adj a b := hEdge
      by_cases hAB : a ∈ S ∨ b ∈ S
      · obtain ⟨v, _, hc⟩ := incident hab hAB
        exact ⟨v.val, (hNew v).trans hc.symm⟩
      · push Not at hAB
        obtain ⟨v, hv⟩ := oldColour hab hAB.1 hAB.2
        exact ⟨v.val, (hOld v).trans hv⟩
  · intro v
    rw [hNew]
    exact hFreshPositive v
  · intro v w
    rw [hNew]
    exact hFreshAbove v w

/-- For a star, the retained core is the singleton root labelled zero. -/
theorem rootedIntegerLabelling_star [Finite V] (G : SimpleGraph V) (root : V)
    (hStar : ∀ v ≠ root, IsLeafAt G v root) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G root label := by
  classical
  let S : Set V := {v | v ≠ root}
  let r : (Sᶜ : Set V) := ⟨root, by simp [S]⟩
  have hRoot (v : (Sᶜ : Set V)) : v = r := Subtype.ext (by simpa [S, r] using v.property)
  have hNoAdj (u v : (Sᶜ : Set V)) : ¬ (G.induce Sᶜ).Adj u v := by
    rw [hRoot u, hRoot v]
    exact (G.induce Sᶜ).irrefl
  have hCore : IsRootedIntegerLabelling (G.induce Sᶜ) r (fun _ => 0) := by
    refine ⟨rfl, fun _ _ _ => Or.inr rfl, ?_, ?_, ?_⟩
    · intro u _ hu _ _ _
      exact (hu (hRoot u)).elim
    · apply (hasDistinctEdgeSums_iff _ _).2
      intro u v _ _ huv _ _
      exact (hNoAdj u v huv).elim
    · intro e he
      induction e using Sym2.inductionOn with
      | _ u v => exact (hNoAdj u v he).elim
  obtain ⟨label, hLabel, _⟩ := restoreIntegerLeavesAtRoot S r
    (fun v hv => hStar v (show v ≠ root from hv)) (fun _ => 0) hCore
  exact ⟨label, hLabel⟩

end HarmoniousTrees
