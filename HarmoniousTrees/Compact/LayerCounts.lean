module

public import HarmoniousTrees.Compact.ForestCut

@[expose] public section

/-! A dominant layer expressed directly in terms of the vertices of a
finite parent-depth trunk. -/

namespace HarmoniousTrees.Compact

open scoped BigOperators

theorem dominant_fibre {V : Type*} [Fintype V] (B seed layers : ℕ)
    (depth : V → ℕ) (hDepth : ∀ v, depth v < layers)
    (hSize : (B+1)^layers*seed < seed+Fintype.card V) :
    ∃ i < layers,
      B*(seed+(Finset.univ.filter (fun v => depth v < i)).card) ≤
        (Finset.univ.filter (fun v => depth v = i)).card := by
  classical
  let priorCount (i : ℕ) := (Finset.univ.filter fun v => depth v < i).card
  let fibre (i : ℕ) := (Finset.univ.filter fun v => depth v = i).card
  have hUpper : priorCount layers = Fintype.card V := by simp [priorCount,hDepth]
  have hZero : priorCount 0 = 0 := by simp [priorCount]
  have hStep (i : ℕ) : priorCount (i+1) = priorCount i+fibre i := by
    let lower := (Finset.univ : Finset V).filter (fun v => depth v < i)
    let equal := (Finset.univ : Finset V).filter (fun v => depth v = i)
    have hEq : (Finset.univ : Finset V).filter (fun v => depth v < i+1) = lower ∪ equal := by
      ext v
      simp only [lower,equal,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
      omega
    have hDis : Disjoint lower equal :=
      Finset.disjoint_left.mpr fun v h₁ h₂ =>
        (Finset.mem_filter.mp h₁).2.ne ((Finset.mem_filter.mp h₂).2)
    change ((Finset.univ : Finset V).filter _).card = lower.card+equal.card
    rw [hEq,Finset.card_union_of_disjoint hDis]
  by_contra! hNone
  have hNone' (i : ℕ) (hi : i < layers) : fibre i ≤ B*(seed+priorCount i) := (hNone i hi).le
  have hBound (i : ℕ) (hi : i ≤ layers) : seed+priorCount i ≤ (B+1)^i*seed := by
    induction i with
    | zero => simp [hZero]
    | succ i ih =>
      have hBound := ih (by omega)
      have hF := hNone' i (by omega)
      rw [hStep,pow_succ]
      calc
        _ ≤ B*(seed+priorCount i)+(seed+priorCount i) := by omega
        _ = (B+1)*(seed+priorCount i) := by ring
        _ ≤ (B+1)*((B+1)^i*seed) := Nat.mul_le_mul_left _ hBound
        _ = _ := by ring
  have h := hBound layers le_rfl
  rw [hUpper] at h
  exact (not_le_of_gt hSize) h

theorem exists_dominant_trunk_layer {V : Type*} [Fintype V] [DecidableEq V]
    (P : ParentDepth V) (B seed : ℕ) (H : Finset V) (hg : P.root ∈ H)
    (hSize : (B+1)^(B+1)*seed < seed+Fintype.card V) :
    ∃ (ends : Finset V) (i : ℕ), i ≤ B ∧
      (P.trunkLeaves H ends).card ≤ H.card+ends.card ∧
      (B+1)*ends.card ≤ (P.trunk H ends).card ∧
      let D := P.trunk H ends
      let hD : P.root ∈ D := P.terminals_in_trunk (Finset.mem_union_left _ hg)
      (∀ v, P.layer hD v ≤ B) ∧
      B*(seed+(Finset.univ.filter (fun v => P.layer hD v < i)).card) ≤
        (Finset.univ.filter (fun v => P.layer hD v = i)).card := by
  obtain ⟨ends,_,hLeaves,hSizeTrunk,hPast⟩ := P.exists_ordinary_trunk B H hg
  let D := P.trunk H ends
  have hD : P.root ∈ D := P.terminals_in_trunk (Finset.mem_union_left _ hg)
  have hDepth : ∀ v : V, P.layer hD v < B+1 := by
    intro v
    obtain ⟨i,hi,hm⟩ := hPast v
    exact Nat.lt_succ_of_le ((P.layer_le hD hm).trans hi)
  obtain ⟨i,hi,hL⟩ := dominant_fibre B seed (B+1) (P.layer hD) hDepth hSize
  exact ⟨ends,i,by omega,hLeaves,hSizeTrunk,fun v => Nat.le_of_lt_succ (hDepth v),hL⟩

end HarmoniousTrees.Compact
