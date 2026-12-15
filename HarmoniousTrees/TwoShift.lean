module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
The two-shift completion rule used for the two-hub cases in
`Harmonious-trees-revised.tex`, lines 4445–4467 and 5814–5827.
-/

namespace HarmoniousTrees.TwoShift

open scoped BigOperators

noncomputable def indicator {G : Type*} (S : Set G) (x : G) : ℤ := by
  classical
  exact if x ∈ S then 1 else 0

def rightWeight {G : Type*} (right : G → Bool) (x : G) : ℤ := (right x).toNat

variable {G : Type*} [AddGroup G]

/-- The balance equation counts arrivals, with no moves out of used rows or into used columns. -/
structure BinaryFlow (step : G) (usedRows usedCols : Set G) (right : G → Bool) : Prop where
  balance : ∀ x, rightWeight right x - rightWeight right (x - step) =
    indicator usedCols x - indicator usedRows x
  row : ∀ x ∈ usedRows, right x = false
  col : ∀ x ∈ usedCols, right (x - step) = false

def destination (step : G) (right : G → Bool) (x : G) : G :=
  if right x then x + step else x

private theorem predecessor_free {step : G} {R C : Set G} {right : G → Bool}
    (h : BinaryFlow step R C right) {y : G} (hy : right (y - step) = true) :
    y - step ∉ R ∧ y ∉ C := by
  refine ⟨fun hR => ?_, fun hC => ?_⟩
  · simpa [hy] using h.row (y - step) hR
  · simpa [hy] using h.col y hC

private theorem stay_iff {step : G} {R C : Set G} {right : G → Bool}
    (h : BinaryFlow step R C right) {y : G} (hy : right (y - step) = false) :
    y ∉ C ↔ y ∉ R ∧ right y = false := by
  have hb := h.balance y
  by_cases hR : y ∈ R <;> by_cases hC : y ∈ C <;> cases hr : right y
  all_goals simp_all [rightWeight, indicator]

/-- The balance equation yields a bijection on all unused sites. -/
theorem matching {step : G} {R C : Set G} {right : G → Bool}
    (h : BinaryFlow step R C right) :
    ∃ e : (Rᶜ : Set G) ≃ (Cᶜ : Set G), ∀ x, (e x).val = destination step right x.val := by
  classical
  have hDestination (x : (Rᶜ : Set G)) : destination step right x.val ∉ C := by
    cases hr : right x.val with
    | false =>
      by_cases hp : right (x.val - step) = true
      · simpa [destination, hr] using (predecessor_free h hp).2
      · have hPred : right (x.val - step) = false := Bool.eq_false_iff.mpr hp
        simpa [destination, hr] using (stay_iff h hPred).mpr ⟨x.property, hr⟩
    | true =>
      have hPred : right (x.val + step - step) = true := by simpa only [add_sub_cancel_right] using hr
      simpa [destination, hr] using (predecessor_free h hPred).2
  let forward (x : (Rᶜ : Set G)) : (Cᶜ : Set G) := ⟨destination step right x.val, hDestination x⟩
  let back (y : (Cᶜ : Set G)) : (Rᶜ : Set G) :=
    if hy : right (y.val - step) = true then ⟨y.val - step, (predecessor_free h hy).1⟩
    else ⟨y.val, ((stay_iff h (Bool.eq_false_iff.mpr hy)).mp y.property).1⟩
  refine ⟨⟨forward, back, ?_, ?_⟩, fun _ => rfl⟩
  · intro x
    apply Subtype.ext
    cases hr : right x.val with
    | false =>
      have hPred : right (x.val - step) ≠ true := by
        intro hp
        have he := h.balance x.val
        have hw : x.val ∉ R := x.property
        have hc := (predecessor_free h hp).2
        simp [rightWeight, indicator, hr, hp, hw, hc] at he
      simp [back, forward, destination, hr, hPred]
    | true => simp [back, forward, destination, hr]
  · intro y
    apply Subtype.ext
    by_cases hy : right (y.val - step) = true
    · simp [back, forward, destination, hy]
    · have hy' : right (y.val - step) = false := Bool.eq_false_iff.mpr hy
      have hStay := ((stay_iff h hy').mp y.property).2
      simp [back, forward, destination, hy, hStay]

/-- A half-open consecutive interval along repeated steps. A cyclic interval can wrap. -/
def progression (start step : G) (length : ℕ) : Set G :=
  {x | ∃ i < length, x = start + i • step}

private theorem progression_le {start step : G} {a b : ℕ} (hab : a ≤ b) :
    progression start step a ⊆ progression start step b := by
  rintro x ⟨i, hi, rfl⟩
  exact ⟨i, hi.trans_le hab, rfl⟩

private theorem progression_predecessor (start step : G) (length : ℕ) (x : G) :
    x - step ∈ progression start step length ↔
      ∃ i : ℕ, 0 < i ∧ i ≤ length ∧ x = start + i • step := by
  constructor
  · rintro ⟨i, hi, he⟩
    refine ⟨i + 1, by omega, by omega, ?_⟩
    simpa [add_nsmul, add_assoc] using congrArg (· + step) he
  · rintro ⟨i, hi, hle, he⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact ⟨j, by omega, by
      rw [he, Nat.succ_eq_add_one, add_nsmul, one_nsmul, ← add_assoc, add_sub_cancel_right]⟩

/-- The difference of interval indicators is a source at its left end and a sink at its right end. -/
theorem progression_jump (start step : G) {length : ℕ} (hLength : 0 < length)
    (hInject : Set.InjOn (fun i : ℕ => start + i • step) (Set.Iic length)) (x : G) :
    indicator (progression start step length) x - indicator (progression start step length) (x - step) =
      indicator {start} x - indicator {start + length • step} x := by
  have hEnds : start ≠ start + length • step := by
    intro h
    have he : (0 : ℕ) = length := hInject (by simp) (by simp) (by simpa using h)
    omega
  by_cases hStart : x = start
  · subst x
    have hMem : start ∈ progression start step length := ⟨0, hLength, by simp⟩
    have hPrev : start - step ∉ progression start step length := by
      intro hp
      obtain ⟨i, hi, hle, he⟩ := (progression_predecessor _ _ _ _).mp hp
      have hZero : (0 : ℕ) = i := hInject (by simp) hle (by simpa using he)
      omega
    simp [indicator, hMem, hPrev, hEnds]
  · by_cases hEnd : x = start + length • step
    · subst x
      have hMem : start + length • step ∉ progression start step length := by
        rintro ⟨i, hi, he⟩
        have hEq : length = i := hInject (by simp) hi.le he
        omega
      have hPrev : start + length • step - step ∈ progression start step length :=
        (progression_predecessor _ _ _ _).mpr ⟨length, hLength, le_rfl, rfl⟩
      simp [indicator, hMem, hPrev, hEnds.symm]
    · have hBoth : x ∈ progression start step length ↔ x - step ∈ progression start step length := by
        rw [progression_predecessor]
        constructor
        · rintro ⟨i, hi, he⟩
          have hi' : i ≠ 0 := fun h => hStart (by simpa [h] using he)
          exact ⟨i, Nat.pos_of_ne_zero hi', hi.le, he⟩
        · rintro ⟨i, _, hi, he⟩
          have hi' : i ≠ length := fun h => hEnd (by simpa [h] using he)
          exact ⟨i, lt_of_le_of_ne hi hi', he⟩
      by_cases hMem : x ∈ progression start step length
      · simp [indicator, hMem, hBoth.mp hMem, hStart, hEnd]
      · have hPrev : x - step ∉ progression start step length := fun hp => hMem (hBoth.mpr hp)
        simp [indicator, hMem, hPrev, hStart, hEnd]

omit [AddGroup G] in
private theorem indicator_insert {a x : G} {S : Set G} (ha : a ∉ S) :
    indicator (insert a S) x = indicator S x + indicator {a} x := by
  classical
  by_cases hx : x = a
  · simp [indicator, hx, ha]
  · have hm : x ∈ insert a S ↔ x ∈ S := Set.mem_insert_iff.trans (or_iff_right hx)
    by_cases hS : x ∈ S
    · simp [indicator, hx, hS, hm.mpr hS]
    · have hi : x ∉ insert a S := fun hx' => hS (hm.mp hx')
      simp [indicator, hx, hS, hi]

noncomputable def changeRun (I : Set G) (value : Bool) (right : G → Bool) (x : G) : Bool := by
  classical
  exact if x ∈ I then value else right x

/-- Add a row at the left endpoint and a column at the right endpoint by clearing a one run. -/
theorem clear_one_run {step start : G} {R C : Set G} {right : G → Bool} {length : ℕ}
    (h : BinaryFlow step R C right) (hLength : 0 < length)
    (hInject : Set.InjOn (fun i : ℕ => start + i • step) (Set.Iic length))
    (hFresh : ∀ x ∈ progression start step (length + 1), x ∉ R ∧ x ∉ C)
    (hOne : ∀ x ∈ progression start step length, right x = true) :
    BinaryFlow step (insert start R) (insert (start + length • step) C)
      (changeRun (progression start step length) false right) := by
  classical
  let finish := start + length • step
  let I := progression start step length
  have hStart : start ∈ I := ⟨0, hLength, by simp⟩
  have hFinish : finish ∈ progression start step (length + 1) := ⟨length, by omega, rfl⟩
  have hSub : I ⊆ progression start step (length + 1) := progression_le (by omega)
  have hPred : finish - step ∈ I :=
    (progression_predecessor _ _ _ _).mpr ⟨length, hLength, le_rfl, rfl⟩
  have hWeight x : rightWeight (changeRun I false right) x =
      rightWeight right x - indicator I x := by
    by_cases hx : x ∈ I
    · simp [rightWeight, changeRun, indicator, hx, hOne x hx]
    · simp [rightWeight, changeRun, indicator, hx]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have hJump := progression_jump start step hLength hInject x
    have hb := h.balance x
    change rightWeight (changeRun I false right) x - rightWeight (changeRun I false right) (x - step) =
        indicator (insert finish C) x - indicator (insert start R) x
    rw [hWeight, hWeight, indicator_insert (hFresh _ hFinish).2, indicator_insert (hFresh _ (hSub hStart)).1]
    change indicator I x - indicator I (x - step) = indicator {start} x - indicator {finish} x at hJump
    omega
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hR
    · exact ite_eq_left hStart
    · have hNot : x ∉ I := fun hx' => (hFresh x (hSub hx')).1 hR
      simpa [changeRun, show x ∉ progression start step length from hNot] using h.row x hR
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with hx | hC
    · have hx' : x - step ∈ I := by simpa only [hx] using hPred
      exact ite_eq_left hx'
    · by_cases hp : x - step ∈ I
      · exact ite_eq_left hp
      · simpa [changeRun, show x - step ∉ progression start step length from hp] using h.col x hC

/-- Add a column at the left endpoint and a row at the right endpoint by filling a zero run. -/
theorem fill_zero_run {step start : G} {R C : Set G} {right : G → Bool} {length : ℕ}
    (h : BinaryFlow step R C right) (hLength : 0 < length)
    (hInject : Set.InjOn (fun i : ℕ => start + i • step) (Set.Iic length))
    (hFresh : ∀ x ∈ progression start step (length + 1), x ∉ R ∧ x ∉ C)
    (hZero : ∀ x ∈ progression start step (length + 1), right x = false) :
    BinaryFlow step (insert (start + length • step) R) (insert start C)
      (changeRun (progression start step length) true right) := by
  classical
  let finish := start + length • step
  let I := progression start step length
  have hSub : I ⊆ progression start step (length + 1) := progression_le (by omega)
  have hStart : start ∈ progression start step (length + 1) := ⟨0, by omega, by simp⟩
  have hFinish : finish ∈ progression start step (length + 1) := ⟨length, by omega, rfl⟩
  have hFinishOutside : finish ∉ I := by
    rintro ⟨i, hi, he⟩
    have hEq : length = i := hInject (by simp) hi.le he
    omega
  have hStartPredOutside : start - step ∉ I := by
    intro hp
    obtain ⟨i, hi, hle, he⟩ := (progression_predecessor _ _ _ _).mp hp
    have hEq : (0 : ℕ) = i := hInject (by simp) hle (by simpa using he)
    omega
  have hStartPredZero : right (start - step) = false := by
    have hb := h.balance start
    have hR := (hFresh start hStart).1
    have hC := (hFresh start hStart).2
    cases hr : right (start - step) <;> simp_all [indicator, rightWeight, hZero start hStart]
  have hWeight x : rightWeight (changeRun I true right) x =
      rightWeight right x + indicator I x := by
    by_cases hx : x ∈ I
    · simp [rightWeight, changeRun, indicator, hx, hZero x (hSub hx)]
    · simp [rightWeight, changeRun, indicator, hx]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have hJump := progression_jump start step hLength hInject x
    have hb := h.balance x
    change rightWeight (changeRun I true right) x - rightWeight (changeRun I true right) (x - step) =
      indicator (insert start C) x - indicator (insert finish R) x
    rw [hWeight, hWeight, indicator_insert (hFresh _ hStart).2, indicator_insert (hFresh _ hFinish).1]
    change indicator I x - indicator I (x - step) = indicator {start} x - indicator {finish} x at hJump
    omega
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with hx | hR
    · have hOut : x ∉ progression start step length := by simpa only [hx] using hFinishOutside
      have hIn : x ∈ progression start step (length + 1) := by simpa only [hx] using hFinish
      simpa [changeRun, hOut] using hZero x hIn
    · have hOut : x ∉ progression start step length := fun hx' => (hFresh x (hSub hx')).1 hR
      simpa [changeRun, hOut] using h.row x hR
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with hx | hC
    · rw [hx]
      simpa [changeRun, show start - step ∉ progression start step length from hStartPredOutside]
        using hStartPredZero
    · have hOut : x - step ∉ progression start step length := by
        intro hp
        obtain ⟨i, _, hi, hx⟩ := (progression_predecessor _ _ _ _).mp hp
        exact (hFresh x ⟨i, Nat.lt_succ_of_le hi, hx⟩).2 hC
      simpa [changeRun, hOut] using h.col x hC

/-- Add a coincident free row and column to a zero run. -/
theorem insert_coincident {step x : G} {R C : Set G} {right : G → Bool}
    (h : BinaryFlow step R C right) (hR : x ∉ R) (hC : x ∉ C)
    (hx : right x = false) (hPrev : right (x - step) = false) :
    BinaryFlow step (insert x R) (insert x C) right := by
  refine ⟨?_, ?_, ?_⟩
  · intro y
    have hb := h.balance y
    rw [indicator_insert hC, indicator_insert hR]
    omega
  · intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact hx
    · exact h.row y hy
  · intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact hPrev
    · exact h.col y hy

/-- A unit-step interval of length less than the modulus has no repeated site. -/
theorem zmod_progression_injective {n length : ℕ} (hLength : length < n) (start : ZMod n) :
    Set.InjOn (fun i : ℕ => start + i • (1 : ZMod n)) (Set.Iic length) := by
  intro a ha b hb hEq
  have ha' : a < n := ha.trans_lt hLength
  have hb' : b < n := hb.trans_lt hLength
  have hCast : (a : ZMod n) = (b : ZMod n) := by simpa [nsmul_eq_mul] using hEq
  simpa only [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] using congrArg ZMod.val hCast

theorem progression_ncard (start step : G) (length : ℕ)
    (hInject : Set.InjOn (fun i : ℕ => start + i • step) (Set.Iic length)) :
    (progression start step length).ncard = length := by
  let visit (i : Fin length) := start + i.val • step
  have hRange : progression start step length = Set.range visit := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.isLt, rfl⟩
  have hInj : Function.Injective visit := fun a b h => Fin.ext (hInject a.isLt.le b.isLt.le h)
  rw [hRange]
  exact (Set.ncard_range_of_injective hInj).trans (Nat.card_fin length)

omit [AddGroup G] in
private theorem sum_indicator_ncard [Fintype G] (S : Set G) :
    (∑ x, indicator S x) = (S.ncard : ℤ) := by
  classical
  change (∑ x, if x ∈ S then (1 : ℤ) else 0) = (S.ncard : ℤ)
  rw [Finset.sum_boole, Set.ncard_eq_toFinset_card]
  have hFilter : Finset.univ.filter (· ∈ S) = S.toFinite.toFinset := by
    ext x
    simp
  rw [hFilter]

/-- Clearing a one run removes `length` shifts, and filling a zero run adds `length`. -/
theorem sum_changeRun [Fintype G] (start step : G) (length : ℕ)
    (hInject : Set.InjOn (fun i : ℕ => start + i • step) (Set.Iic length))
    (right : G → Bool) (old fill : Bool)
    (hConstant : ∀ x ∈ progression start step length, right x = old) :
    (∑ x, rightWeight (changeRun (progression start step length) fill right) x) =
      (∑ x, rightWeight right x) + ((fill.toNat : ℤ) - old.toNat) * length := by
  classical
  let I := progression start step length
  let delta := (fill.toNat : ℤ) - old.toNat
  have hWeight (x : G) : rightWeight (changeRun I fill right) x =
      rightWeight right x + delta * indicator I x := by
    by_cases hx : x ∈ I
    · simp [rightWeight, changeRun, delta, indicator, hx, hConstant x hx]
    · simp [rightWeight, changeRun, indicator, hx]
  calc
    _ = (∑ x, (rightWeight right x + delta * indicator I x)) :=
      Finset.sum_congr rfl (fun x _ => hWeight x)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_indicator_ncard, progression_ncard _ _ _ hInject]

end HarmoniousTrees.TwoShift
