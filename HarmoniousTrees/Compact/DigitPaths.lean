module

public import HarmoniousTrees.DigitTrades
public import HarmoniousTrees.TradeWalk
public import HarmoniousTrees.FiniteExpectations
public import Mathlib.Algebra.Module.BigOperators

@[expose] public section

/-! Base-r digit paths have the prescribed displacement, independent of the sampled groups. -/

namespace HarmoniousTrees.Compact

open Finset TradeWalk DenseExact
open scoped BigOperators

variable {G I : Type*} [AddCommGroup G]

structure DigitPathGroup (shift : I → G) (displacement : G) where
  x : I
  y : I
  z : I
  w : I
  represents : (shift y - shift x) + (shift w - shift z) = displacement

def DigitPathGroup.word {shift : I → G} {d : G} (group : DigitPathGroup shift d) : List (I × I) :=
  [(group.y, group.x), (group.w, group.z)]

theorem shiftSum_append (shift : I → G) (p q : List (I × I)) :
    shiftSum shift (p ++ q) = shiftSum shift p + shiftSum shift q := by
  simp [shiftSum]

theorem DigitPathGroup.shift_of_word {shift : I → G} {d : G} (group : DigitPathGroup shift d) :
    shiftSum shift group.word = d := by
  simpa [shiftSum, DigitPathGroup.word] using group.represents

def repeatWord (p : List (I × I)) (j : ℕ) : List (I × I) := (List.replicate j p).flatten

@[simp] theorem repeatWord_length (p : List (I × I)) (j : ℕ) :
    (repeatWord p j).length = j * p.length := by
  induction j with
  | zero => simp [repeatWord]
  | succ j ih =>
    simp only [repeatWord, List.replicate_succ, List.flatten_cons, List.length_append]
    change p.length + (repeatWord p j).length = (j + 1) * p.length
    rw [ih, Nat.succ_mul, Nat.add_comm]

theorem shiftSum_repeatWord (shift : I → G) (p : List (I × I)) (j : ℕ) :
    shiftSum shift (repeatWord p j) = j • shiftSum shift p := by
  induction j with
  | zero => simp [repeatWord, shiftSum]
  | succ j ih =>
    simp only [repeatWord, List.replicate_succ, List.flatten_cons] at ih ⊢
    rw [shiftSum_append, ih, succ_nsmul, add_comm]

theorem shiftSum_flatMap {A : Type*} (shift : I → G) (indices : List A)
    (words : A → List (I × I)) :
    shiftSum shift (indices.flatMap words) = (indices.map (fun j => shiftSum shift (words j))).sum := by
  induction indices with
  | nil => rfl
  | cons j rest ih =>
    simp only [List.flatMap_cons, shiftSum_append, ih, List.map_cons, List.sum_cons]

def digitWord (shift : I → G) (unit : G) (r D z : ℕ)
    (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • unit)) : List (I × I) :=
  (List.finRange D).flatMap fun j => repeatWord (group j).word (DigitTrades.digit r z j.val)

theorem digit_displacement_le (r z j : ℕ) : DigitTrades.digit r z j * r ^ j ≤ z := by
  unfold DigitTrades.digit
  exact (Nat.mul_le_mul_right _ (Nat.mod_le _ _)).trans (Nat.div_mul_le_self _ _)

theorem digitWord_length_le (shift : I → G) (unit : G) {r D z : ℕ} (hr : 0 < r)
    (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • unit)) :
    (digitWord shift unit r D z group).length ≤ D * (2 * (r - 1)) := by
  simp only [digitWord, List.length_flatMap, repeatWord_length,
    DigitPathGroup.word, List.length_cons, List.length_nil]
  rw [← List.ofFn_id, List.map_ofFn, List.sum_ofFn]
  calc
    _ ≤ ∑ _j : Fin D, 2 * (r - 1) := by
      apply sum_le_sum
      intro j _
      have hDigit : DigitTrades.digit r z j.val < r := Nat.mod_lt _ hr
      change DigitTrades.digit r z j.val * 2 ≤ 2 * (r - 1)
      omega
    _ = _ := by simp

theorem digitWord_displacement (shift : I → G) (unit : G) {r D z : ℕ} (hz : z < r ^ D)
    (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • unit)) :
    shiftSum shift (digitWord shift unit r D z group) = z • unit := by
  rw [digitWord, shiftSum_flatMap]
  simp only [shiftSum_repeatWord, DigitPathGroup.shift_of_word, ← mul_nsmul]
  rw [← List.ofFn_id, List.map_ofFn]
  have hNat : ∑ j ∈ range D, r ^ j * DigitTrades.digit r z j = z := by
    have h : ∑ j ∈ range D, DigitTrades.digit r z j * r ^ j = z := by exact_mod_cast DigitTrades.digitSum hz
    simpa only [mul_comm] using h
  rw [List.sum_ofFn]
  simp only [Function.comp_id]
  have hFin : ∑ j : Fin D, r ^ j.val * DigitTrades.digit r z j.val = z :=
    (Fin.sum_univ_eq_sum_range (fun j : ℕ => r ^ j * DigitTrades.digit r z j) D).trans hNat
  rw [← Finset.sum_smul, hFin]

/-- Uniform digit increments produce uniform endpoints after any independent shift. -/
theorem shifted_permuted_uniform_endpoint {A : Type*} [Fintype A] [Fintype G]
    (law : FiniteLaw A) (offset : A → G) (perm : Equiv.Perm G) (target : G) :
    (law.pair (FiniteLaw.uniform G)).probability (fun p => offset p.1 + perm p.2 = target) =
      1 / (Fintype.card G : ℝ) := by
  have hAtom (a : A) :
      (FiniteLaw.uniform G).probability (fun z => offset a + perm z = target) =
        1 / (Fintype.card G : ℝ) := by
    have hTest : (fun z => offset a + perm z = target) = (fun z => z = perm.symm (target - offset a)) := by
      funext z
      apply propext
      constructor
      · intro h
        apply perm.injective
        rw [perm.apply_symm_apply, eq_sub_iff_add_eq]
        rwa [add_comm]
      · intro h
        rw [h, perm.apply_symm_apply]
        abel
    rw [hTest, FiniteLaw.probability_atom]
    simp [FiniteLaw.uniform, one_div]
  rw [FiniteLaw.pair_probability]
  change (∑ a, law.weight a * (FiniteLaw.uniform G).probability (fun z => offset a + perm z = target)) = _
  simp only [hAtom, ← sum_mul, law.total, one_mul]

theorem shifted_uniform_endpoint {A : Type*} [Fintype A] [Fintype G]
    (law : FiniteLaw A) (offset : A → G) (target : G) :
    (law.pair (FiniteLaw.uniform G)).probability (fun p => offset p.1 + p.2 = target) =
      1 / (Fintype.card G : ℝ) :=
  shifted_permuted_uniform_endpoint law offset (.refl G) target

end HarmoniousTrees.Compact
