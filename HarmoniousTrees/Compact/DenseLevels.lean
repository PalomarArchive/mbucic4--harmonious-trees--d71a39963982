module

public import HarmoniousTrees.Compact.DenseMarking
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! Add one depth residue class to bound the length of every unmarked segment. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem exists_small_depth_class (depth : V → ℕ) {M : ℕ} (hM : 0 < M) :
    ∃ r : Fin M, ((univ : Finset V).filter (fun v => depth v % M=r.val)).card ≤ Fintype.card V / M := by
  classical
  let r₀ : Fin M := ⟨0,hM⟩
  let depthClass (v : V) : Fin M := ⟨depth v % M,Nat.mod_lt _ hM⟩
  let size (r : Fin M) := ((univ : Finset V).filter (fun v => depthClass v=r)).card
  obtain ⟨r,_,hMin⟩ := (univ : Finset (Fin M)).exists_min_image size ⟨r₀,mem_univ _⟩
  have hSize : ∑ r, size r = Fintype.card V := by
    simp only [size,card_eq_sum_ones,sum_filter]
    rw [sum_comm]
    simp
  have hCount : size r*M ≤ Fintype.card V := by
    have h := sum_le_sum (fun s (hs : s ∈ (univ : Finset (Fin M))) => hMin s hs)
    rw [hSize,sum_const,card_univ,Fintype.card_fin] at h
    change M*size r ≤ _ at h
    rwa [Nat.mul_comm] at h
  refine ⟨r,?_⟩
  have hSet : (univ : Finset V).filter (fun v => depth v % M=r.val) =
      (univ : Finset V).filter (fun v => depthClass v=r) := by
    ext v
    simp only [mem_filter,mem_univ,true_and,Fin.ext_iff]
    rfl
  rw [hSet]
  exact (Nat.le_div_iff_mul_le hM).mpr hCount

theorem exists_marking_with_short_segments (parent : V → Option V) (depth : V → ℕ)
    (H : Finset V) {M : ℕ} (hM : 0 < M) :
    ∃ (S : Finset V) (r : Fin M), H ⊆ S ∧ S.card ≤ 2*(H.card+Fintype.card V/M) ∧
      (∀ u ∉ S, (markedChildren parent S u).card ≤ 1) ∧
      ∀ v ∉ S, depth v % M ≠ r.val := by
  obtain ⟨r,hr⟩ := exists_small_depth_class depth hM
  let D := (univ : Finset V).filter (fun v => depth v % M=r.val)
  obtain ⟨S,hS,hCount,hClose⟩ := exists_closed_marking parent (H ∪ D)
  refine ⟨S,r,fun x hx => hS (mem_union_left _ hx),?_,hClose,?_⟩
  · exact hCount.trans (Nat.mul_le_mul_left 2 ((card_union_le _ _).trans (Nat.add_le_add_left hr _)))
  · exact fun v hv hd => hv (hS (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hd⟩)))

theorem consecutive_depths_hit_class {M : ℕ} (start : ℕ) (r : Fin M) :
    ∃ j : Fin M, (start+j.val)%M=r.val := by
  let hit := start % M
  have hM : 0 < M := Nat.zero_lt_of_lt r.isLt
  have hHit : hit < M := Nat.mod_lt start hM
  have hr : r.val < M := r.isLt
  by_cases h : hit ≤ r.val
  · let j : Fin M := ⟨r.val-hit,by omega⟩
    have hJ : j.val%M=j.val := Nat.mod_eq_of_lt j.isLt
    refine ⟨j,?_⟩
    rw [Nat.add_mod,hJ,show start%M+j.val = r.val by dsimp only [j]; change hit+(r.val-hit)=r.val; omega,
      Nat.mod_eq_of_lt hr]
  · let j : Fin M := ⟨M+r.val-hit,by omega⟩
    have hJ : j.val%M=j.val := Nat.mod_eq_of_lt j.isLt
    refine ⟨j,?_⟩
    rw [Nat.add_mod,hJ,show start%M+j.val=r.val+M by dsimp only [j]; change hit+(M+r.val-hit)=r.val+M; omega]
    simp [Nat.mod_eq_of_lt hr]

end

end HarmoniousTrees.CompactDense
