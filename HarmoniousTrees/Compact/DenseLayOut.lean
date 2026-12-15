module

public import HarmoniousTrees.Compact.DenseForestLevels

@[expose] public section

/-! A depth coordinate and the bounded levels for a parent-oriented forest. -/

open Finset
open scoped Classical

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def forestDepth (parent : V → Option V) (rank : V → ℕ)
    (hRank : ∀ v u, parent v=some u → rank u < rank v) : V → ℕ :=
  (measure rank).wf.fix fun v before =>
    if h : ∃ u, parent v=some u then before h.choose (hRank v _ h.choose_spec)+1 else 0

theorem forestDepth_root (parent : V → Option V) (rank : V → ℕ)
    (hRank : ∀ v u, parent v=some u → rank u < rank v) {v : V} (hv : parent v=none) :
    forestDepth parent rank hRank v=0 := by
  rw [forestDepth,WellFounded.fix_eq]
  have h : ¬∃ u, parent v=some u := by simp [hv]
  rw [dite_eq_right h]

theorem forestDepth_child (parent : V → Option V) (rank : V → ℕ)
    (hRank : ∀ v u, parent v=some u → rank u < rank v) {v u : V} (hv : parent v=some u) :
    forestDepth parent rank hRank v=forestDepth parent rank hRank u+1 := by
  nth_rw 1 [forestDepth]
  rw [WellFounded.fix_eq]
  let h : ∃ x, parent v=some x := ⟨u,hv⟩
  rw [dite_eq_left h]
  exact congrArg (fun x => forestDepth parent rank hRank x+1) (Option.some.inj (h.choose_spec.symm.trans hv))

theorem exists_dense_forest_layers (parent : V → Option V) (rank : V → ℕ)
    (hRank : ∀ v u, parent v=some u → rank u < rank v) (high : Finset V) {M : ℕ} (hM : 0 < M) :
    let roots := (univ : Finset V).filter (fun v => parent v=none)
    ∃ (S : Finset V) (level : V → ℕ), high ∪ roots ⊆ S ∧ S.card ≤ 2*(high.card+roots.card+Fintype.card V/M) ∧
      (∀ v, level v < M) ∧ (∀ v, level v=0 ↔ v ∈ S) ∧
      (∀ v u, v ∉ S → parent v=some u → level v=level u+1) ∧
      (∀ u ∉ S, (markedChildren parent S u).card ≤ 1) ∧
      ((univ : Finset V).filter (fun u => u ∉ S ∧ (markedChildren parent S u).Nonempty)).card ≤ S.card := by
  intro roots
  let depth := forestDepth parent rank hRank
  have hDepth (v u : V) (h : parent v=some u) : depth u+1=depth v := (forestDepth_child parent rank hRank h).symm
  obtain ⟨S,r,hBase,hCount,hClosed,hResidue⟩ := exists_marking_with_short_segments parent depth (high ∪ roots) hM
  let level := levelBelowMark parent depth hDepth S
  have hLevel (v : V) : level v < M := levelBelowMark_lt_modulus parent depth hDepth S r
    (fun w h => not_not.mp fun hn => hResidue w hn h) v
  have hZero (v : V) : level v=0 ↔ v ∈ S := by
    rw [show level v = levelBelowMark parent depth hDepth S v from rfl,levelBelowMark_eq]
    by_cases h : v ∈ S
    · simp [h]
    · have hParent : parent v ≠ none := fun hp => h (hBase (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hp⟩)))
      cases hp : parent v with
      | none => exact (hParent hp).elim
      | some u => simp [h]
  exact ⟨S,level,hBase,hCount.trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (card_union_le high roots) _)),
    hLevel,hZero,(fun _ _ => levelBelowMark_parent parent depth hDepth S),hClosed,marked_exceptional_card_le parent S⟩

end

end HarmoniousTrees.CompactDense
