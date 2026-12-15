module

public import HarmoniousTrees.Compact.ExactBlock
public import HarmoniousTrees.Compact.AffineChoices

@[expose] public section

/-! The six cyclic block site formulas as affine forms in the free slots. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

open Compact

variable {I : Type*} [DecidableEq I] [Fintype I] {n : ℕ} [NeZero n]

def slotIndicator (j i : I) : ℤ := if j=i then 1 else 0

def slotCoeff (p : Equiv.Perm I) (form : Fin 6 × I) (i : I) : ℤ :=
  let j := form.2
  let u k := slotIndicator k i
  ![u (p j), u j-u (p j), u (p j), -(u (p (p j))), u j, u (p j)-u (p (p j))] form.1

def slotConstant (P : BlockPlan I (ZMod n)) (form : Fin 6 × I) : ZMod n :=
  let j := form.2
  let b := P.input 1
  ![-b j,b j,-b j+P.phase j,P.input 2 j+b (P.previous j)-P.phase (P.previous j),
    0,P.input 0 j+b (P.previous j)] form.1

def blockSlotForm (P : BlockPlan I (ZMod n)) (form : Fin 6 × I) : AffineForm I (ZMod n) :=
  ⟨fun i => slotCoeff P.previous form i,slotConstant P form⟩

private theorem sum_slot (assigned : I → ZMod n) (j : I) :
    (∑ i, (if j=i then (1 : ZMod n) else 0)*assigned i) = assigned j := by
  simp [ite_mul, Finset.sum_ite_eq]

private theorem sum_slot_int (assigned : I → ZMod n) (j : I) :
    (∑ i, (slotIndicator j i : ZMod n)*assigned i) = assigned j := by
  calc
    _ = ∑ i, (if j=i then (1 : ZMod n) else 0)*assigned i := by
      apply sum_congr rfl
      intro i _
      unfold slotIndicator
      split_ifs <;> norm_num
    _ = _ := sum_slot assigned j

theorem blockSlotForm_eval (P : BlockPlan I (ZMod n)) (form : Fin 6 × I) :
    (blockSlotForm P form).eval P.slot =
      ![P.x form.2,P.y form.2,P.X form.2,P.Y form.2,P.slot form.2,P.Z form.2] form.1 := by
  obtain ⟨f,j⟩ := form
  fin_cases f
  · change -P.input 1 j + (∑ i, (slotIndicator (P.previous j) i : ZMod n)*P.slot i) = P.x j
    rw [sum_slot_int,BlockPlan.x]
    abel
  · change P.input 1 j + (∑ i, (Int.cast (slotIndicator j i-slotIndicator (P.previous j) i) : ZMod n)*P.slot i) = P.y j
    simp only [Int.cast_sub,sub_mul,sum_sub_distrib,sum_slot_int,BlockPlan.y,BlockPlan.x]
    abel
  · change -P.input 1 j + P.phase j +
      (∑ i, (slotIndicator (P.previous j) i : ZMod n)*P.slot i) = P.X j
    simp only [sum_slot_int,BlockPlan.X,BlockPlan.x]
    abel
  · change P.input 2 j+P.input 1 (P.previous j)-P.phase (P.previous j) +
      (∑ i, (Int.cast (-slotIndicator (P.previous (P.previous j)) i) : ZMod n)*P.slot i) = P.Y j
    simp only [Int.cast_neg,neg_mul,sum_neg_distrib,sum_slot_int,BlockPlan.Y,BlockPlan.X,BlockPlan.x]
    abel
  · change 0+(∑ i, (slotIndicator j i : ZMod n)*P.slot i) = P.slot j
    rw [sum_slot_int,zero_add]
  · change P.input 0 j+P.input 1 (P.previous j) +
      (∑ i, (Int.cast (slotIndicator (P.previous j) i-slotIndicator (P.previous (P.previous j)) i) : ZMod n)*
        P.slot i) = P.Z j
    simp only [Int.cast_sub,sub_mul,sum_sub_distrib,sum_slot_int,BlockPlan.Z,BlockPlan.y,BlockPlan.x]
    abel

theorem slotCoeff_abs_le_one (p : Equiv.Perm I) (form : Fin 6 × I) (i : I) :
    |slotCoeff p form i| ≤ 1 := by
  obtain ⟨f,j⟩ := form
  fin_cases f
  all_goals simp only [slotCoeff,slotIndicator,Matrix.cons_val_succ,Matrix.cons_val_zero]
  all_goals split_ifs <;> norm_num

private def incidentSlotForms (p : Equiv.Perm I) (i : I) : Finset (Fin 6 × I) :=
  (univ : Finset (Fin 8)).image (fun q =>
    ![(0, p.symm i), (1,i), (1,p.symm i), (2,p.symm i),
      (3,p.symm (p.symm i)), (4,i), (5,p.symm i), (5,p.symm (p.symm i))] q)

theorem count_slot_coeff_occurrences (p : Equiv.Perm I) (i : I) :
    ((univ : Finset (Fin 6 × I)).filter (fun f => slotCoeff p f i ≠ 0)).card ≤ 8 := by
  classical
  have hSub : ((univ : Finset (Fin 6 × I)).filter (fun f => slotCoeff p f i ≠ 0)) ⊆ incidentSlotForms p i := by
    rintro ⟨f,j⟩ hf
    have h := (mem_filter.mp hf).2
    have h1 (hEq : p j = i) : j = p.symm i := (p.eq_symm_apply).mpr hEq
    have h2 (hEq : p (p j) = i) : j = p.symm (p.symm i) :=
      (p.eq_symm_apply).mpr ((p.eq_symm_apply).mpr hEq)
    fin_cases f
    · have he : p j = i := by simpa [slotCoeff,slotIndicator] using h
      exact mem_image.mpr ⟨0,mem_univ _,by rw [h1 he]; rfl⟩
    · by_cases hj : j = i
      · exact mem_image.mpr ⟨1,mem_univ _,by subst j; rfl⟩
      · have he : p j = i := by simpa [slotCoeff,slotIndicator,hj] using h
        exact mem_image.mpr ⟨2,mem_univ _,by rw [h1 he]; rfl⟩
    · have he : p j = i := by simpa [slotCoeff,slotIndicator] using h
      exact mem_image.mpr ⟨3,mem_univ _,by rw [h1 he]; rfl⟩
    · have he : p (p j) = i := by simpa [slotCoeff,slotIndicator] using h
      exact mem_image.mpr ⟨4,mem_univ _,by rw [h2 he]; rfl⟩
    · have he : j = i := by simpa [slotCoeff,slotIndicator] using h
      exact mem_image.mpr ⟨5,mem_univ _,by subst j; rfl⟩
    · by_cases hj : p j = i
      · exact mem_image.mpr ⟨6,mem_univ _,by rw [h1 hj]; rfl⟩
      · have he : p (p j) = i := by simpa [slotCoeff,slotIndicator,hj] using h
        exact mem_image.mpr ⟨7,mem_univ _,by rw [h2 he]; rfl⟩
  exact (card_le_card hSub).trans (by simpa [incidentSlotForms] using
    (card_image_le : ((univ : Finset (Fin 8)).image _).card ≤ univ.card))

def positiveSlot (p : Equiv.Perm I) (f : Fin 6 × I) : Option I :=
  let j := f.2
  ![some (p j),some j,some (p j),none,some j,some (p j)] f.1

def negativeSlot (p : Equiv.Perm I) (f : Fin 6 × I) : Option I :=
  let j := f.2
  ![none,some (p j),none,some (p (p j)),none,some (p (p j))] f.1

private theorem slotCoeff_eq_slot_indicators (p : Equiv.Perm I) (f : Fin 6 × I) (i : I) :
    slotCoeff p f i = (if positiveSlot p f = some i then 1 else 0) -
      (if negativeSlot p f = some i then 1 else 0) := by
  obtain ⟨f,j⟩ := f
  fin_cases f <;> simp [slotCoeff,slotIndicator,positiveSlot,negativeSlot]

private theorem slots_distinct (p : Equiv.Perm I) (hp : ∀ j, p j ≠ j)
    (f : Fin 6 × I) (j : I) :
    ¬(positiveSlot p f = some j ∧ negativeSlot p f = some j) := by
  obtain ⟨f,i⟩ := f
  fin_cases f <;> simp [positiveSlot,negativeSlot]
  · rintro rfl h
    exact hp i h
  · rintro h₁ h₂
    exact hp (p i) (h₂.trans h₁.symm)

theorem slotCoeff_eq_one_iff (p : Equiv.Perm I) (hp : ∀ j, p j ≠ j)
    (f : Fin 6 × I) (i : I) : slotCoeff p f i = 1 ↔ positiveSlot p f = some i := by
  rw [slotCoeff_eq_slot_indicators]
  have h := slots_distinct p hp f i
  by_cases hp' : positiveSlot p f = some i <;> by_cases hn' : negativeSlot p f = some i <;> simp_all

theorem slotCoeff_eq_neg_one_iff (p : Equiv.Perm I) (hp : ∀ j, p j ≠ j)
    (f : Fin 6 × I) (i : I) : slotCoeff p f i = -1 ↔ negativeSlot p f = some i := by
  rw [slotCoeff_eq_slot_indicators]
  have h := slots_distinct p hp f i
  by_cases hp' : positiveSlot p f = some i <;> by_cases hn' : negativeSlot p f = some i <;> simp_all

private theorem slot_eq_of_cases {a b : Option I} (h : ∀ i : I, a=some i ↔ b=some i) : a=b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some i => exact (by simpa using (h i).mpr rfl)
  | some i => exact ((h i).mp rfl).symm

theorem slotCoeff_eq_iff (p : Equiv.Perm I) (hp : ∀ j, p j ≠ j) (f g : Fin 6 × I) :
    slotCoeff p f = slotCoeff p g ↔
      positiveSlot p f = positiveSlot p g ∧ negativeSlot p f = negativeSlot p g := by
  constructor
  · intro h
    refine ⟨slot_eq_of_cases (fun i => ?_),slot_eq_of_cases (fun i => ?_)⟩
    · simp only [← slotCoeff_eq_one_iff p hp,h]
    · simp only [← slotCoeff_eq_neg_one_iff p hp,h]
  · rintro ⟨hPos,hNeg⟩
    funext i
    simp only [slotCoeff_eq_slot_indicators,hPos,hNeg]

end HarmoniousTrees.CompactDense
