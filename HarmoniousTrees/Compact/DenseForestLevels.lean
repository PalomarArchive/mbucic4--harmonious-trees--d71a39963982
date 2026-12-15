module

public import HarmoniousTrees.Compact.DenseLevels

@[expose] public section

/-! Order the unmarked forest in boundedly many levels below the marked set. -/

namespace HarmoniousTrees.CompactDense

open Finset
open scoped Classical

noncomputable section

variable {V : Type*} [DecidableEq V]

def levelBelowMark (parent : V → Option V) (depth : V → ℕ)
    (hDepth : ∀ v u, parent v=some u → depth u+1=depth v) (marks : Finset V) : V → ℕ :=
  (measure depth).wf.fix fun v earlier =>
    if v ∈ marks then 0 else
      if h : ∃ u, parent v=some u then
        earlier h.choose (show depth h.choose < depth v by rw [← hDepth _ _ h.choose_spec]; omega)+1
      else 0

theorem levelBelowMark_eq (parent : V → Option V) (depth : V → ℕ)
    (hDepth : ∀ v u, parent v=some u → depth u+1=depth v) (marks : Finset V) (v : V) :
    levelBelowMark parent depth hDepth marks v =
      if v ∈ marks then 0 else (parent v).elim 0 (fun u => levelBelowMark parent depth hDepth marks u+1) := by
  nth_rw 1 [levelBelowMark]
  rw [WellFounded.fix_eq]
  by_cases h : v ∈ marks
  · simp [h]
  · by_cases hp : ∃ u, parent v=some u
    · rw [ite_eq_right h,dite_eq_left hp,ite_eq_right h]
      exact (congrArg (fun p : Option V => p.elim 0 (fun u => levelBelowMark parent depth hDepth marks u+1))
        hp.choose_spec).symm
    · have hNone : parent v=none := by
        cases hP : parent v with
        | none => rfl
        | some u => exact (hp ⟨u,hP⟩).elim
      rw [ite_eq_right h,dite_eq_right hp,ite_eq_right h,hNone]
      rfl

theorem levelBelowMark_parent (parent : V → Option V) (depth : V → ℕ)
    (hDepth : ∀ v u, parent v=some u → depth u+1=depth v) (marks : Finset V)
    {v u : V} (hv : v ∉ marks) (hu : parent v=some u) :
    levelBelowMark parent depth hDepth marks v = levelBelowMark parent depth hDepth marks u+1 := by
  rw [levelBelowMark_eq,ite_eq_right hv,hu]
  rfl

theorem levelBelowMark_trace (parent : V → Option V) (depth : V → ℕ)
    (hDepth : ∀ v u, parent v=some u → depth u+1=depth v) (marks : Finset V) :
    let level := levelBelowMark parent depth hDepth marks
    ∀ k : ℕ, ∀ v : V, k < level v →
      ∃ u, depth u+k=depth v ∧ level u+k=level v ∧ u ∉ marks := by
  intro level k
  induction k with
  | zero =>
    intro v hv
    have hNot : v ∉ marks := by
      intro h
      have hh : level v=0 := by dsimp only [level]; rw [levelBelowMark_eq,ite_eq_left h]
      omega
    exact ⟨v,by simp,by simp,hNot⟩
  | succ k ih =>
    intro v hv
    have hNot : v ∉ marks := by
      intro h
      have hh : level v=0 := by dsimp only [level]; rw [levelBelowMark_eq,ite_eq_left h]
      omega
    cases h : parent v with
    | none =>
      have hh : level v=0 := by
        dsimp only [level]
        rw [levelBelowMark_eq,ite_eq_right hNot,h]
        rfl
      omega
    | some u =>
      have hStep : level v=level u+1 := levelBelowMark_parent parent depth hDepth marks hNot h
      have hDu := hDepth v u h
      obtain ⟨w,hD,hLevel,hW⟩ := ih u (by omega)
      exact ⟨w,by omega,by omega,hW⟩

theorem levelBelowMark_lt_modulus (parent : V → Option V) (depth : V → ℕ)
    (hDepth : ∀ v u, parent v=some u → depth u+1=depth v) (marks : Finset V)
    {M : ℕ} (r : Fin M) (hMarks : ∀ v, depth v % M=r.val → v ∈ marks) :
    ∀ v, levelBelowMark parent depth hDepth marks v < M := by
  let level := levelBelowMark parent depth hDepth marks
  intro v
  by_contra! h
  change M ≤ level v at h
  have hM : 0 < M := Nat.zero_lt_of_lt r.isLt
  obtain ⟨w,hDw,_,_⟩ := levelBelowMark_trace parent depth hDepth marks (M-1) v
    (by change M-1 < level v; omega)
  obtain ⟨j,hj⟩ := consecutive_depths_hit_class (depth v-(M-1)) r
  let k := M-1-j.val
  have hjLt := j.isLt
  obtain ⟨u,hDu,_,hNot⟩ := levelBelowMark_trace parent depth hDepth marks k v
    (by change k < level v; dsimp only [k]; omega)
  have hCompute : depth u = depth v-(M-1)+j.val := by dsimp only [k] at hDu; omega
  exact hNot (hMarks u (hCompute ▸ hj))

end

end HarmoniousTrees.CompactDense
