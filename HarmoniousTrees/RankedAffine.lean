module

public import HarmoniousTrees.Main
public import Mathlib.Data.Int.Interval

@[expose] public section

/-! Finite affine forbidden-value counting for one stage of the ranked
labelling construction. -/

namespace HarmoniousTrees.RankedAffine

@[ext] structure Affine where
  slope : ℤ
  offset : ℤ
  deriving DecidableEq

def Affine.eval (f : Affine) (a : ℤ) : ℤ := f.slope * a + f.offset

def Affine.nonzero (f : Affine) : Prop := f.slope ≠ 0 ∨ f.offset ≠ 0

def Affine.diff (f g : Affine) : Affine := ⟨f.slope - g.slope, f.offset - g.offset⟩

def Affine.avoid (f : Affine) (b : ℤ) : Affine := ⟨f.slope, f.offset - b⟩

def Affine.childAndColour (child colour : Affine) (j : ℤ) : Affine :=
  ⟨child.slope + j * colour.slope, child.offset + j * colour.offset⟩

@[simp] theorem Affine.eval_diff (f g : Affine) (a : ℤ) :
    (f.diff g).eval a = f.eval a - g.eval a := by
  simp only [Affine.diff, Affine.eval]
  ring

@[simp] theorem Affine.eval_avoid (f : Affine) (b a : ℤ) :
    (f.avoid b).eval a = f.eval a - b := by
  simp only [Affine.avoid, Affine.eval]
  ring

@[simp] theorem Affine.eval_childAndColour (child colour : Affine) (j a : ℤ) :
    (child.childAndColour colour j).eval a = child.eval a + j * colour.eval a := by
  simp only [Affine.childAndColour, Affine.eval]
  ring

theorem Affine.diff_nonzero {f g : Affine} (h : f ≠ g) : (f.diff g).nonzero := by
  change f.slope - g.slope ≠ 0 ∨ f.offset - g.offset ≠ 0
  by_contra! hn
  apply h
  exact Affine.ext (sub_eq_zero.mp hn.1) (sub_eq_zero.mp hn.2)

theorem Affine.avoid_nonzero {f : Affine} (h : f.slope ≠ 0) (b : ℤ) :
    (f.avoid b).nonzero :=
  Or.inl h

/-- For a new edge, the slope of its child is either zero or the edge
slope itself, so each of the two extra tests excludes at most one value. -/
theorem Affine.childAndColour_nonzero {child colour : Affine}
    (hc : colour.slope = 1 ∨ colour.slope = -1)
    (hChild : child.slope = 0 ∨ child.slope = colour.slope)
    {j : ℤ} (hj : 0 < j) : (child.childAndColour colour j).nonzero := by
  left
  change child.slope + j * colour.slope ≠ 0
  rcases hChild with h | h <;> rcases hc with he | he <;> rw [h, he] <;> omega

private theorem Affine.zero_at_most_once {f : Affine} (hn : f.nonzero) {a b : ℤ}
    (ha : f.eval a = 0) (hb : f.eval b = 0) : a = b := by
  have hs : f.slope ≠ 0 := by
    intro h
    have hc : f.offset = 0 := by simpa [Affine.eval, h] using ha
    exact hn.elim (fun hs => hs h) (fun hc' => hc' hc)
  have he : f.slope * (a - b) = 0 := by
    rw [mul_sub]
    unfold Affine.eval at ha hb
    omega
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hs)

/-- In an interval with one more integer than tests, a value avoids every
test that is a nonzero affine function. -/
theorem exists_integer_avoiding_affine (A : ℤ) (tests : Finset Affine)
    (hNonzero : ∀ f ∈ tests, f.nonzero) :
    ∃ a ∈ Set.Icc A (A + (tests.card : ℤ)), ∀ f ∈ tests, f.eval a ≠ 0 := by
  classical
  let interval := Finset.Icc A (A + (tests.card : ℤ))
  have hInt : interval.card = tests.card + 1 := by
    change (Finset.Icc A (A + (tests.card : ℤ))).card = _
    rw [Int.card_Icc]
    omega
  by_contra hNone
  have hHit (a : interval) : ∃ f ∈ tests, f.eval a.val = 0 := by
    by_contra hAvoid
    apply hNone
    exact ⟨a.val, Finset.mem_Icc.mp a.property, fun f hf he => hAvoid ⟨f, hf, he⟩⟩
  choose pick hpick hZero using hHit
  let assign (a : interval) : tests := ⟨pick a, hpick a⟩
  have hInj : Function.Injective assign := by
    intro a b h
    have he : pick a = pick b := congrArg Subtype.val h
    exact Subtype.ext (Affine.zero_at_most_once (hNonzero _ (hpick a)) (hZero a) (he.symm ▸ hZero b))
  have hCard := Fintype.card_le_of_injective assign hInj
  simp only [Fintype.card_coe] at hCard
  omega

/-- Assign a common magnitude to a batch. New affine expressions are
pairwise distinct at the chosen magnitude, avoid all blocked values and
satisfy the additional nonzero affine tests. -/
theorem exists_batch_magnitude (A : ℤ) (new : Finset Affine) (blocked : Finset ℤ) (extra : Finset Affine)
    (hSlope : ∀ f ∈ new, f.slope ≠ 0) (hExtra : ∀ f ∈ extra, f.nonzero) :
    ∃ a ∈ Set.Icc A (A + (new.card * new.card + new.card * blocked.card + extra.card : ℕ)),
      (∀ f ∈ new, ∀ g ∈ new, f.eval a = g.eval a → f = g) ∧
      (∀ f ∈ new, f.eval a ∉ blocked) ∧
      (∀ f ∈ extra, f.eval a ≠ 0) := by
  classical
  let within := (new ×ˢ new).filter (fun p => p.1 ≠ p.2)
  let against := new ×ˢ blocked
  let diff (p : Affine × Affine) := p.1.diff p.2
  let avoid (p : Affine × ℤ) := p.1.avoid p.2
  let tests := within.image diff ∪ against.image avoid ∪ extra
  have hNonzero (f : Affine) (hf : f ∈ tests) : f.nonzero := by
    rcases Finset.mem_union.mp hf with h | h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
        exact Affine.diff_nonzero (Finset.mem_filter.mp hp).2
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
        exact Affine.avoid_nonzero (hSlope _ (Finset.mem_product.mp hp).1) _
    · exact hExtra f h
  have hTestCount : tests.card ≤ new.card * new.card + new.card * blocked.card + extra.card := by
    have hWithin : (within.image diff).card ≤ new.card * new.card := by
      apply Finset.card_image_le.trans
      simpa only [Finset.card_product] using
        Finset.card_le_card (show within ⊆ new ×ˢ new from Finset.filter_subset _ _)
    have hAgainst : (against.image avoid).card ≤ new.card * blocked.card := by
      simpa only [against, Finset.card_product] using (Finset.card_image_le (s := against) (f := avoid))
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add hWithin hAgainst)) _)
  obtain ⟨a, ha, hAvoid⟩ := exists_integer_avoiding_affine A tests hNonzero
  have hTestCountZ : (tests.card : ℤ) ≤ (new.card * new.card + new.card * blocked.card + extra.card : ℕ) := by
    exact_mod_cast hTestCount
  refine ⟨a, ⟨ha.1, ha.2.trans (by omega)⟩, ?_, ?_, ?_⟩
  · intro f hf g hg he
    by_contra hne
    have hin : f.diff g ∈ tests := Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
      (Or.inl (Finset.mem_image.mpr ⟨(f, g), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hf, hg⟩, hne⟩, rfl⟩))))
    exact hAvoid _ hin ((f.eval_diff g a).trans (sub_eq_zero.mpr he))
  · intro f hf hab
    have hin : f.avoid (f.eval a) ∈ tests := Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
      (Or.inr (Finset.mem_image.mpr ⟨(f, f.eval a), Finset.mem_product.mpr ⟨hf, hab⟩, rfl⟩))))
    exact hAvoid _ hin ((f.eval_avoid (f.eval a) a).trans (sub_self _))
  · exact fun f hf => hAvoid f (Finset.mem_union.mpr (Or.inr hf))

/-- If the batch and extra tests have constant size and the blocked set
grows linearly in the positive rank, the magnitude needs only a linear
interval in that rank. -/
theorem exists_batch_magnitude_of_rank (A : ℤ) (new : Finset Affine) (blocked : Finset ℤ)
    (extra : Finset Affine) {i N B D F : ℕ} (hi : 0 < i)
    (hN : new.card ≤ N) (hBlocked : blocked.card ≤ B * i + D) (hF : extra.card ≤ F)
    (hSlope : ∀ f ∈ new, f.slope ≠ 0) (hExtra : ∀ f ∈ extra, f.nonzero) :
    ∃ a ∈ Set.Icc A (A + ((N * N + N * (B + D) + F) * i : ℕ)),
      (∀ f ∈ new, ∀ g ∈ new, f.eval a = g.eval a → f = g) ∧
      (∀ f ∈ new, f.eval a ∉ blocked) ∧
      (∀ f ∈ extra, f.eval a ≠ 0) := by
  obtain ⟨a, ha, hInj, hAvoid, hTests⟩ := exists_batch_magnitude A new blocked extra hSlope hExtra
  have hMulOne (x : ℕ) : x ≤ x * i := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left x hi
  have hBlocked' : blocked.card ≤ (B + D) * i := by
    rw [Nat.add_mul]
    exact hBlocked.trans (Nat.add_le_add_left (hMulOne D) _)
  have hBudget :
      new.card * new.card + new.card * blocked.card + extra.card ≤ (N * N + N * (B + D) + F) * i := by
    calc
      _ ≤ (N * N) * i + N * ((B + D) * i) + F * i :=
        Nat.add_le_add
          (Nat.add_le_add ((Nat.mul_le_mul hN hN).trans (hMulOne _)) (Nat.mul_le_mul hN hBlocked'))
          (hF.trans (hMulOne _))
      _ = _ := by ring
  have hBudgetZ : ((new.card * new.card + new.card * blocked.card + extra.card : ℕ) : ℤ) ≤
      ((N * N + N * (B + D) + F) * i : ℕ) := by exact_mod_cast hBudget
  exact ⟨a, ⟨ha.1, ha.2.trans (by omega)⟩, hInj, hAvoid, hTests⟩

end HarmoniousTrees.RankedAffine
