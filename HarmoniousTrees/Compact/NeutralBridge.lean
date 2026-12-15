module

public import HarmoniousTrees.Compact.AffineChoices
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.Interval

@[expose] public section

/-! The eleven-edge neutral bridge in the compact manuscript. -/

namespace HarmoniousTrees.Compact

open scoped BigOperators

def pathSums {A : Type*} [Add A] : List A → List A
  | a :: b :: xs => (a+b) :: pathSums (b :: xs)
  | _ => []

theorem pathSums_append_overlap {A : Type*} [Add A] (left : List A) (middle : A) (right : List A) :
    pathSums (left ++ middle :: right) =
      pathSums (left ++ [middle]) ++ pathSums (middle :: right) := by
  induction left with
  | nil => rfl
  | cons a tail ih =>
    cases tail with
    | nil => simp [pathSums]
    | cons b bs =>
      change (a+b) :: pathSums (b :: (bs ++ middle :: right)) =
        (a+b) :: (pathSums (b :: (bs ++ [middle])) ++ pathSums (middle :: right))
      exact congrArg ((a+b) :: ·) ih

def NeutralGap {A : Type*} [Add A] (p q : A) (internal : List A) : Prop :=
  (pathSums (p :: internal ++ [q])).Perm (q :: internal)

theorem NeutralGap.append {A : Type*} [Add A] {p q r : A} {xs ys : List A}
    (h : NeutralGap p q xs) (h' : NeutralGap q r ys) : NeutralGap p r (xs ++ q :: ys) := by
  unfold NeutralGap at *
  have ht : p :: (xs ++ q :: ys) ++ [r] = (p :: xs) ++ q :: (ys ++ [r]) := by simp
  rw [ht,pathSums_append_overlap]
  exact (h.append h').trans (List.perm_middle.trans (List.perm_middle.symm.cons r))

section Algebra

variable {A : Type*} [CommRing A]

def bridgeInternal (p q w : A) : List A :=
  let t := 2*w+p-q
  [2*t-p,-t,2*t,-w-2*t,w,q-w,t-p,t,-2*t,-w]

theorem bridge_neutral (p q w : A) : NeutralGap p q (bridgeInternal p q w) := by
  classical
  let t := 2*w+p-q
  let x₁ := 2*t-p
  let x₂ := -t
  let x₃ := 2*t
  let x₄ := -w-2*t
  let x₅ := w
  let x₆ := q-w
  let x₇ := t-p
  let x₈ := t
  let x₉ := -2*t
  let x₁₀ := -w
  have hColours : pathSums (p :: bridgeInternal p q w ++ [q]) =
      [x₃,x₇,x₈,x₁₀,x₉,q,x₅,x₁,x₂,x₄,x₆] := by
    dsimp [bridgeInternal,pathSums,t,x₁,x₂,x₃,x₄,x₅,x₆,x₇,x₈,x₉,x₁₀]
    repeat' apply congrArg₂ List.cons
    all_goals ring
  unfold NeutralGap
  rw [hColours]
  change List.Perm [x₃,x₇,x₈,x₁₀,x₉,q,x₅,x₁,x₂,x₄,x₆]
    [q,x₁,x₂,x₃,x₄,x₅,x₆,x₇,x₈,x₉,x₁₀]
  apply List.perm_iff_count.mpr
  intro a
  simp only [List.count_cons,List.count_nil]
  omega

def bridgeSlopes (A : Type*) [CommRing A] : Fin 10 → A :=
  ![4,-2,4,-5,1,-1,2,2,-4,-1]

def bridgeOffsets (p q : A) : Fin 10 → A :=
  ![p-2*q,-p+q,2*p-2*q,-2*p+2*q,0,q,-q,p-q,-2*p+2*q,0]

def bridgeForm (p q : A) (i : Fin 10) : AffineForm Unit A :=
  ⟨fun _ => bridgeSlopes A i, bridgeOffsets p q i⟩

theorem bridge_values (p q w : A) :
    bridgeInternal p q w = List.ofFn (fun i => (bridgeForm p q i).eval (fun _ => w)) := by
  simp [bridgeInternal,List.ofFn_succ,bridgeForm,bridgeSlopes,bridgeOffsets,AffineForm.eval]
  ring_nf
  simp

theorem bridgeForm_slope_nonzero [CharZero A] (p q : A) (i : Fin 10) :
    (bridgeForm p q i).coeff () ≠ 0 := by
  fin_cases i <;> norm_num [bridgeForm,bridgeSlopes]

theorem bridgeForm_injective [CharZero A] {p q : A} (hp : p ≠ 0) (hq : q ≠ 0) :
    Function.Injective (bridgeForm p q) := by
  intro i j h
  have hc := congrArg (fun f : AffineForm Unit A => f.coeff ()) h
  have hd := congrArg (fun f : AffineForm Unit A => f.constant) h
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals exfalso
  all_goals norm_num [bridgeForm,bridgeSlopes,bridgeOffsets] at hc
  all_goals
    norm_num [bridgeForm,bridgeSlopes,bridgeOffsets] at hd
    first
    | contradiction
    | exact hp (by linear_combination hd)
    | exact hq (by linear_combination hd)
    | exact hp (by linear_combination -hd)
    | exact hq (by linear_combination -hd)

end Algebra

section Choice

variable {A : Type*} [CommRing A] [IsDomain A] [CharZero A] [DecidableEq A]

/-- The fresh parameter for one neutral bridge, with a linear candidate count. -/
theorem exists_neutral_bridge (p q : A) (hp : p ≠ 0) (hq : q ≠ 0)
    (forbidden options : Finset A) (hOptions : 20 * (10 + forbidden.card) < options.card) :
    ∃ w ∈ options, (bridgeInternal p q w).Nodup ∧
      (∀ x ∈ bridgeInternal p q w, x ∉ forbidden) ∧ NeutralGap p q (bridgeInternal p q w) := by
  classical
  let sites : Finset ((Fin 10) ⊕ forbidden) := Finset.univ
  let forms : (Fin 10 ⊕ forbidden) → AffineForm Unit A :=
    Sum.elim (bridgeForm p q) (fun x => ⟨fun _ => 0,x.val⟩)
  have hInj : Set.InjOn forms (sites : Set ((Fin 10) ⊕ forbidden)) := by
    rintro (i|a) _ (j|b) _ h
    · exact congrArg Sum.inl (bridgeForm_injective hp hq h)
    · exact ((bridgeForm_slope_nonzero p q i)
        (congrArg (fun f : AffineForm Unit A => f.coeff ()) h)).elim
    · exact ((bridgeForm_slope_nonzero p q j)
        (congrArg (fun f : AffineForm Unit A => f.coeff ()) h.symm)).elim
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun f : AffineForm Unit A => f.constant) h))
  have hSupport : (sites.filter (fun f => () ∈ (forms f).support)).card ≤ 10 := by
    have hImg : sites.filter (fun f => () ∈ (forms f).support) ⊆
        (Finset.univ : Finset (Fin 10)).image (Sum.inl : Fin 10 → (Fin 10) ⊕ forbidden) := by
      intro a ha
      cases a with
      | inl i => exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      | inr w =>
        have he := (Finset.mem_filter.mp ha).2
        simp [forms] at he
    exact (Finset.card_le_card hImg).trans ((Finset.card_image_le).trans_eq (by simp))
  have hCard : sites.card = 10 + forbidden.card := by simp [sites,Fintype.card_sum]
  obtain ⟨a,ha,hDifferent⟩ := exists_distinct_affine_values sites forms (fun _ => options)
    hInj (fun x => by
      cases x
      rw [hCard]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hSupport)).trans_lt hOptions)
  let w := a ()
  have hConst : a = fun _ => w := by funext x; cases x; rfl
  have hNewInj : Function.Injective (fun i : Fin 10 => (bridgeForm p q i).eval a) := by
    intro i j h
    have hs (c : (Fin 10) ⊕ forbidden) : c ∈ sites := Finset.mem_univ _
    exact Sum.inl.inj (hDifferent (hs _) (hs _) h)
  refine ⟨w,ha (),?_,?_,bridge_neutral p q w⟩
  · rw [bridge_values,← hConst]
    exact List.nodup_ofFn_ofInjective hNewInj
  · intro x hx hForbid
    rw [bridge_values,← hConst] at hx
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hx
    have hs (c : (Fin 10) ⊕ forbidden) : c ∈ sites := Finset.mem_univ _
    have hEval : (forms (Sum.inl i)).eval a = (forms (Sum.inr ⟨x,hForbid⟩)).eval a := by
      change (bridgeForm p q i).eval a = _
      simpa [forms,AffineForm.eval] using hi
    cases hDifferent (hs _) (hs _) hEval

end Choice

end HarmoniousTrees.Compact
