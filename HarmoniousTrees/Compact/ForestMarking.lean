module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic

@[expose] public section

/-! Closing the marked set of a rooted forest under parents with two marked children. -/

namespace HarmoniousTrees.Compact

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

def markedChildren (parent : V → Option V) (S : Finset V) (v : V) : Finset V :=
  S.filter (fun w => parent w = some v)

private def internalChildren (parent : V → Option V) (S : Finset V) : Finset V :=
  S.filter (fun w => ∃ v ∈ S, parent w = some v)

omit [Fintype V] in
private theorem internalChildren_grows (parent : V → Option V) (S : Finset V) {v : V} (hv : v ∉ S) :
    (internalChildren parent S).card + (markedChildren parent S v).card ≤
      (internalChildren parent (insert v S)).card := by
  have hDisjoint : Disjoint (internalChildren parent S) (markedChildren parent S v) := by
    apply Finset.disjoint_left.mpr
    intro w hw hwv
    obtain ⟨_, u, hu, hpu⟩ := mem_filter.mp hw
    have hpv := (mem_filter.mp hwv).2
    have he : u = v := Option.some.inj (hpu.symm.trans hpv)
    exact hv (he ▸ hu)
  rw [← card_union_of_disjoint hDisjoint]
  apply card_le_card
  intro w hw
  rcases mem_union.mp hw with hOld | hChild
  · obtain ⟨hwS, u, hu, hpu⟩ := mem_filter.mp hOld
    exact mem_filter.mpr ⟨mem_insert_of_mem hwS, u, mem_insert_of_mem hu, hpu⟩
  · obtain ⟨hwS, hpv⟩ := mem_filter.mp hChild
    exact mem_filter.mpr ⟨mem_insert_of_mem hwS, v, mem_insert_self _ _, hpv⟩

/-- Every outside vertex with a marked child can be assigned a different
such child. This estimate does not depend on the shape of the forest. -/
theorem card_outside_parents_le_marks (parent : V → Option V) (S : Finset V) :
    ((univ \ S).filter fun v => (markedChildren parent S v).Nonempty).card ≤ S.card := by
  classical
  let owners := (univ \ S).filter fun v => (markedChildren parent S v).Nonempty
  have hChild (v : V) (hv : v ∈ owners) : ∃ w ∈ S, parent w = some v := by
    obtain ⟨w, hw⟩ := (mem_filter.mp hv).2
    exact ⟨w, (mem_filter.mp hw).1, (mem_filter.mp hw).2⟩
  let chooseChild (v : owners) : S :=
    ⟨(hChild v.val v.property).choose, (hChild v.val v.property).choose_spec.1⟩
  have hInj : Function.Injective chooseChild := by
    intro u v he
    have h₁ : parent (chooseChild u).val = some u.val := (hChild u.val u.property).choose_spec.2
    have h₂ : parent (chooseChild v).val = some v.val := (hChild v.val v.property).choose_spec.2
    rw [he, h₂] at h₁
    exact Subtype.ext (Option.some.inj h₁).symm
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using Nat.card_le_card_of_injective chooseChild hInj

/-- Adding a parent of two earlier marked children increases the count of
internal children by at least two. Thus the closure costs at most one
additional mark per initial mark. -/
theorem exists_closed_marks (parent : V → Option V) (H : Finset V) :
    ∃ S : Finset V, H ⊆ S ∧ S.card ≤ 2 * H.card ∧
      (∀ v ∉ S, (markedChildren parent S v).card ≤ 1) ∧
      ((univ \ S).filter fun v => (markedChildren parent S v).Nonempty).card ≤ S.card := by
  classical
  let admissible := (univ : Finset (Finset V)).filter fun S =>
    H ⊆ S ∧ 2 * (S.card - H.card) ≤ (internalChildren parent S).card
  have hH : H ∈ admissible := mem_filter.mpr ⟨mem_univ _, le_rfl, by simp⟩
  obtain ⟨S, hS, hMax⟩ := Finset.exists_mem_eq_sup admissible ⟨H, hH⟩ Finset.card
  obtain ⟨_, hSub, hBudget⟩ := mem_filter.mp hS
  have hInt : (internalChildren parent S).card ≤ S.card := card_le_card (filter_subset _ _)
  refine ⟨S, hSub, by omega, ?_, card_outside_parents_le_marks parent S⟩
  intro v hv
  by_contra ht
  have hV : 2 ≤ (markedChildren parent S v).card := by omega
  have hNew : insert v S ∈ admissible := by
    refine mem_filter.mpr ⟨mem_univ _, fun x hx => mem_insert_of_mem (hSub hx), ?_⟩
    have hGrow := internalChildren_grows parent S hv
    have hSH : H.card ≤ S.card := card_le_card hSub
    rw [card_insert_of_notMem hv]
    omega
  have hLe : (insert v S).card ≤ S.card := hMax ▸ Finset.le_sup (f := Finset.card) hNew
  rw [card_insert_of_notMem hv] at hLe
  omega

omit [DecidableEq V] in
private theorem exists_small_depth_class (depth : V → ℕ) {M : ℕ} (hM : 0 < M) :
    ∃ r : Fin M, (univ.filter (fun v => depth v % M = r.val)).card ≤ Fintype.card V / M := by
  let : NeZero M := ⟨hM.ne'⟩
  let bucket (v : V) : Fin M := ⟨depth v % M, Nat.mod_lt _ hM⟩
  let size (r : Fin M) := ((univ : Finset V).filter (fun v => bucket v = r)).card
  obtain ⟨r, _, hMin⟩ := Finset.exists_min_image (univ : Finset (Fin M)) size univ_nonempty
  have hTotal : Fintype.card V = ∑ t, size t := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  have hMain : size r * M ≤ Fintype.card V := by
    rw [hTotal, show size r * M = ∑ _t : Fin M, size r by simp [mul_comm]]
    exact sum_le_sum (fun t ht => hMin t ht)
  refine ⟨r, ?_⟩
  have hEq : (univ.filter (fun v => depth v % M = r.val)) =
      univ.filter (fun v => bucket v = r) := by
    ext v
    simp [bucket, Fin.ext_iff]
  rw [hEq]
  exact (Nat.le_div_iff_mul_le hM).mpr hMain

private theorem depth_class_hits {M : ℕ} (r : Fin M) (d : ℕ) :
    ∃ j : Fin M, (d + j.val) % M = r.val := by
  have hM : 0 < M := Nat.zero_lt_of_lt r.isLt
  have hd : d % M < M := Nat.mod_lt _ hM
  by_cases h : d % M ≤ r.val
  · let k := r.val - d % M
    have hk : k < M := lt_of_le_of_lt (Nat.sub_le _ _) r.isLt
    have hSum : d % M + k = r.val := by dsimp [k]; omega
    refine ⟨⟨k, hk⟩, ?_⟩
    change (d + k) % M = r.val
    rw [Nat.add_mod, Nat.mod_eq_of_lt hk, hSum, Nat.mod_eq_of_lt r.isLt]
  · let k := M + r.val - d % M
    have hk : k < M := by dsimp [k]; omega
    have hSum : d % M + k = M + r.val := by dsimp [k]; omega
    refine ⟨⟨k, hk⟩, ?_⟩
    change (d + k) % M = r.val
    rw [Nat.add_mod, Nat.mod_eq_of_lt hk, hSum, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt r.isLt]

/-- Choosing the smallest depth class also hits every run of consecutive
depths of length M, at the required cost. -/
theorem exists_closed_marks_with_depth_cut (parent : V → Option V) (depth : V → ℕ)
    (H : Finset V) {M : ℕ} (hM : 0 < M) :
    ∃ S : Finset V, H ⊆ S ∧ S.card ≤ 2 * (H.card + Fintype.card V / M) ∧
      (∀ v ∉ S, (markedChildren parent S v).card ≤ 1) ∧
      ((univ \ S).filter fun v => (markedChildren parent S v).Nonempty).card ≤ S.card ∧
      ∀ (d : ℕ) (path : Fin M → V), (∀ j, depth (path j) = d + j.val) → ∃ j, path j ∈ S := by
  obtain ⟨r, hSmall⟩ := exists_small_depth_class depth hM
  let C := univ.filter (fun v => depth v % M = r.val)
  obtain ⟨S, hSub, hCard, hClosed, hParents⟩ := exists_closed_marks parent (H ∪ C)
  have hUnion : (H ∪ C).card ≤ H.card + Fintype.card V / M := (card_union_le _ _).trans (by
    change C.card ≤ _ at hSmall
    omega)
  refine ⟨S, Finset.subset_union_left.trans hSub, hCard.trans (Nat.mul_le_mul_left _ hUnion), hClosed, hParents, ?_⟩
  intro d path hDepth
  obtain ⟨j, hj⟩ := depth_class_hits r d
  refine ⟨j, hSub (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ?_⟩))⟩
  rw [hDepth j]
  exact hj

end HarmoniousTrees.Compact
