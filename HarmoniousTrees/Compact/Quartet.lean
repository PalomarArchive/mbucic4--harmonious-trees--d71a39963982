module

public import HarmoniousTrees.FiniteExpectations
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! The four labels in a palette group, and their two-coordinate laws. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact

variable {G : Type*} [AddCommGroup G]

def quartet (d : G) (p : G × G × G) : Fin 4 → G :=
  ![p.1, p.2.1, p.2.2, d + p.1 + p.2.2 - p.2.1]

theorem quartet_displacement (d : G) (p : G × G × G) :
    (quartet d p 1 - quartet d p 0) + (quartet d p 3 - quartet d p 2) = d := by
  simp [quartet]
  abel

private theorem quartet_pair_equiv_lt (d : G) {i j : Fin 4} (hij : i < j) :
    ∃ e : (G × G × G) ≃ (G × G × G), ∀ p, (e p).1 = quartet d p i ∧ (e p).2.1 = quartet d p j := by
  fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij
  · exact ⟨Equiv.refl _, fun _ => ⟨rfl, rfl⟩⟩
  · refine ⟨Equiv.prodCongr (Equiv.refl G) (Equiv.prodComm G G), ?_⟩
    exact fun _ => ⟨rfl, rfl⟩
  · refine ⟨{
      toFun := fun p => (p.1, d + p.1 + p.2.2 - p.2.1, p.2.2)
      invFun := fun p => (p.1, d + p.1 + p.2.2 - p.2.1, p.2.2)
      left_inv := ?_
      right_inv := ?_ }, fun _ => ⟨rfl, rfl⟩⟩
    all_goals
      rintro ⟨x, y, z⟩
      simp
  · refine ⟨{
      toFun := fun p => (p.2.1, p.2.2, p.1)
      invFun := fun p => (p.2.2, p.1, p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }, fun _ => ⟨rfl, rfl⟩⟩
  · refine ⟨{
      toFun := fun p => (p.2.1, d + p.1 + p.2.2 - p.2.1, p.2.2)
      invFun := fun p => (p.2.1 + p.1 - d - p.2.2, p.1, p.2.2)
      left_inv := ?_
      right_inv := ?_ }, fun _ => ⟨rfl, rfl⟩⟩
    all_goals
      rintro ⟨x, y, z⟩
      simp only [Prod.mk.injEq, and_true, true_and]
      abel
  · refine ⟨{
      toFun := fun p => (p.2.2, d + p.1 + p.2.2 - p.2.1, p.2.1)
      invFun := fun p => (p.2.1 + p.2.2 - d - p.1, p.2.2, p.1)
      left_inv := ?_
      right_inv := ?_ }, fun _ => ⟨rfl, rfl⟩⟩
    all_goals
      rintro ⟨x, y, z⟩
      simp only [Prod.mk.injEq, and_true, true_and]
      abel

/-- Any two positions are the first two coordinates of an invertible change of variables. -/
theorem quartet_pair_equiv (d : G) {i j : Fin 4} (hij : i ≠ j) :
    ∃ e : (G × G × G) ≃ (G × G × G), ∀ p, (e p).1 = quartet d p i ∧ (e p).2.1 = quartet d p j := by
  rcases lt_or_gt_of_ne hij with hLt | hGt
  · exact quartet_pair_equiv_lt d hLt
  · obtain ⟨e, he⟩ := quartet_pair_equiv_lt d hGt
    let swap : (G × G × G) ≃ (G × G × G) :=
      { toFun := fun p => (p.2.1, p.1, p.2.2)
        invFun := fun p => (p.2.1, p.1, p.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact ⟨e.trans swap, fun p => ⟨(he p).2, (he p).1⟩⟩

variable [Fintype G]

theorem probability_uniform_permute {A : Type*} [Fintype A] [Nonempty A]
    (e : Equiv.Perm A) (P : A → Prop) :
    (FiniteLaw.uniform A).probability (fun x => P (e x)) =
      (FiniteLaw.uniform A).probability P := by
  classical
  unfold FiniteLaw.probability
  apply Fintype.sum_equiv e
  intro x
  rfl

private theorem uniform_pair {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] :
    (FiniteLaw.uniform A).pair (FiniteLaw.uniform B) = FiniteLaw.uniform (A × B) := by
  exact FiniteLaw.uniform_of_constant _ (fun _ _ => rfl)

/-- Every ordered pair of distinct positions has the independent uniform law. -/
theorem quartet_probability_pair (d : G) {i j : Fin 4} (hij : i ≠ j) (P : G × G → Prop) :
    (FiniteLaw.uniform (G × G × G)).probability (fun p => P (quartet d p i, quartet d p j)) =
      (FiniteLaw.uniform (G × G)).probability P := by
  obtain ⟨e, he⟩ := quartet_pair_equiv d hij
  have hEvent : (fun p => P (quartet d p i, quartet d p j)) =
      (fun p => P ((e p).1, (e p).2.1)) := by
    funext p
    rw [(he p).1, (he p).2]
  rw [hEvent, probability_uniform_permute e (fun p => P (p.1, p.2.1))]
  rw [← uniform_pair, ← uniform_pair (A := G) (B := G), FiniteLaw.pair_probability,
    FiniteLaw.pair_probability]
  apply sum_congr rfl
  intro x _
  congr 1
  rw [FiniteLaw.pair_probability]
  unfold FiniteLaw.probability
  apply sum_congr rfl
  intro y _
  by_cases hy : P (x, y) <;> simp [hy, FiniteLaw.total]

omit [Fintype G] in
private theorem neq_add_one (i : Fin 4) : i ≠ i + 1 := by
  fin_cases i <;> decide

/-- A single colour or label coordinate in a group is uniform. -/
theorem quartet_probability_one (d : G) (i : Fin 4) (P : G → Prop) :
    (FiniteLaw.uniform (G × G × G)).probability (fun p => P (quartet d p i)) =
      (FiniteLaw.uniform G).probability P := by
  rw [quartet_probability_pair d (neq_add_one i) (fun q => P q.1)]
  rw [← uniform_pair, FiniteLaw.pair_probability, FiniteLaw.probability]
  apply sum_congr rfl
  intro x _
  by_cases hx : P x <;> simp [hx, FiniteLaw.probability, FiniteLaw.total]

theorem probability_uniform_mem {A : Type*} [Fintype A] [Nonempty A] (S : Finset A) :
    (FiniteLaw.uniform A).probability (fun x => x ∈ S) = (S.card : ℝ) / Fintype.card A := by
  classical
  unfold FiniteLaw.probability
  calc
    _ = ∑ x, @ite ℝ (x ∈ S) (Finset.decidableMem x S) ((FiniteLaw.uniform A).weight x) 0 := by
      apply sum_congr rfl
      intro x _
      by_cases hx : x ∈ S <;> simp [hx]
    _ = ∑ x ∈ S, (FiniteLaw.uniform A).weight x := by
      calc
        _ = ∑ x ∈ (univ : Finset A).filter (fun x => x ∈ S), (FiniteLaw.uniform A).weight x :=
          (sum_filter ..).symm
        _ = _ := by rw [filter_mem_eq_inter, univ_inter]
    _ = _ := by simp [FiniteLaw.uniform, div_eq_mul_inv]

/-- In particular either proposed increment meets any set with its uniform probability. -/
theorem quartet_probability_increment [DecidableEq G] (d : G) {i j : Fin 4} (hij : i ≠ j)
    (S : Finset G) :
    (FiniteLaw.uniform (G × G × G)).probability (fun p => quartet d p j - quartet d p i ∈ S) =
      (S.card : ℝ) / Fintype.card G := by
  rw [quartet_probability_pair d hij (fun q => q.2 - q.1 ∈ S), ← uniform_pair,
    FiniteLaw.pair_probability]
  have hTrans (x : G) : (FiniteLaw.uniform G).probability (fun y => y - x ∈ S) =
      (S.card : ℝ) / Fintype.card G := by
    calc
      _ = (FiniteLaw.uniform G).probability (fun y => (Equiv.subRight x) y ∈ S) := by
        simp only [Equiv.subRight_apply]
      _ = _ := (probability_uniform_permute (Equiv.subRight x) (fun y => y ∈ S)).trans
        (probability_uniform_mem S)
  simp only [hTrans, ← sum_mul, FiniteLaw.total, one_mul]

theorem quartet_probability_offset_mem (d : G) (i : Fin 4) (offset : G) (S : Finset G) :
    (FiniteLaw.uniform (G × G × G)).probability (fun p => quartet d p i + offset ∈ S) =
      (S.card : ℝ) / Fintype.card G := by
  rw [quartet_probability_one d i (fun x => x + offset ∈ S)]
  calc
    _ = (FiniteLaw.uniform G).probability (fun x => (Equiv.addRight offset) x ∈ S) := rfl
    _ = _ := (probability_uniform_permute (Equiv.addRight offset) (fun x => x ∈ S)).trans
      (probability_uniform_mem S)

/-- An affine test involving two different proposal positions has the same
hit probability after fixing the first position. -/
theorem quartet_probability_pair_offset (d : G) {i j : Fin 4} (hij : i ≠ j)
    (offset : G → G) (perm : Equiv.Perm G) (S : Finset G) :
    (FiniteLaw.uniform (G × G × G)).probability
      (fun p => offset (quartet d p i) + perm (quartet d p j) ∈ S) = (S.card : ℝ) / Fintype.card G := by
  rw [quartet_probability_pair d hij (fun p => offset p.1 + perm p.2 ∈ S), ← uniform_pair,
    FiniteLaw.pair_probability]
  have hInner (x : G) : (FiniteLaw.uniform G).probability (fun y => offset x + perm y ∈ S) =
      (S.card : ℝ) / Fintype.card G := by
    let e := perm.trans (Equiv.addLeft (offset x))
    exact (probability_uniform_permute e (fun g => g ∈ S)).trans (probability_uniform_mem S)
  simp only [hInner, ← sum_mul, FiniteLaw.total, one_mul]

end HarmoniousTrees.Compact
