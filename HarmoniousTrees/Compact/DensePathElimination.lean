module

public import HarmoniousTrees.Compact.DenseExceptionalRepair
public import HarmoniousTrees.Compact.DensePathBalance
public import HarmoniousTrees.Compact.ExactWeightGeometry

@[expose] public section

/-! Clear all exceptional colour pairs while recording the paths that were filled. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

open DenseExact Compact HallPaige

noncomputable section

variable {n : ℕ} [NeZero n]

structure PathCharge (n : ℕ) where
  first : ZMod n
  last : ZMod n
  phase : ZMod n
  phase_eq : 2 • phase=last-first-6
  phase_nontrivial : 2 • phase ≠ 0
  phase_ne_two : phase ≠ 2
  phase_ne_neg_two : phase ≠ -2

def PathCharge.amount (q : PathCharge n) : ZMod n := q.first+q.phase+2

def pathRepairLeft (K L Z : Finset (ZMod n)) : CyclicParts n := ![K,L,Z]

def pathRepairBan (raw current : CyclicParts n) : Finset (ZMod n) :=
  (raw 0 \ current 0) ∪ (raw 1 \ current 1) ∪ (raw 2 \ current 2)

inductive PathRepairSequence : List (PathCharge n) → CyclicParts n → CyclicParts n → Prop where
  | done (S : CyclicParts n) : PathRepairSequence [] S S
  | take (q : PathCharge n) (tail : List (PathCharge n)) (S next : CyclicParts n)
      (x t : ZMod n) (hx : x ∈ S 0) (ht : t ∈ S 2) (ht' : t+q.phase ∈ S 2)
      (hDistinct : Function.Injective (exceptionalInterior x q.first t q.phase 2))
      (hInside : ∀ j, exceptionalInterior x q.first t q.phase 2 j ∈ S 1)
      (rest : PathRepairSequence tail
        (pathRepairLeft ((S 0).erase x) (S 1 \ univ.image (exceptionalInterior x q.first t q.phase 2))
          (S 2 \ {t,t+q.phase})) next) : PathRepairSequence (q::tail) S next

private theorem ban_card_after_path (raw S : CyclicParts n) (x t : ZMod n) (q : PathCharge n) :
    (pathRepairBan raw (pathRepairLeft ((S 0).erase x)
      (S 1 \ univ.image (exceptionalInterior x q.first t q.phase 2)) (S 2 \ {t,t+q.phase}))).card ≤
    (pathRepairBan raw S).card+8 := by
  let newLabels := univ.image (exceptionalInterior x q.first t q.phase 2)
  have hL : newLabels.card ≤ 5 := card_image_le.trans_eq (by simp)
  have hZ : ({t,t+q.phase} : Finset (ZMod n)).card ≤ 2 := (card_insert_le _ _).trans_eq (by simp)
  have hSub : pathRepairBan raw (pathRepairLeft ((S 0).erase x) (S 1 \ newLabels) (S 2 \ {t,t+q.phase})) ⊆
      pathRepairBan raw S ∪ {x} ∪ newLabels ∪ {t,t+q.phase} := by
    intro y hy
    change y ∈ (raw 0 \ (S 0).erase x) ∪ (raw 1 \ (S 1 \ newLabels)) ∪ (raw 2 \ (S 2 \ {t,t+q.phase})) at hy
    simp only [pathRepairBan,mem_union,mem_sdiff,mem_erase,mem_singleton,mem_insert] at hy ⊢
    grind only
  refine (card_le_card hSub).trans ?_
  have h1 := card_union_le (pathRepairBan raw S) {x}
  have h2 := card_union_le (pathRepairBan raw S ∪ {x}) newLabels
  have h3 := card_union_le (pathRepairBan raw S ∪ {x} ∪ newLabels) {t,t+q.phase}
  rw [card_singleton] at h1
  omega

theorem eliminate_dense_path_charges (raw : CyclicParts n)
    (shifts : Fin 3 → Fin 3 → Finset (ZMod n)) (hZero : ∀ i j, 0 ∈ shifts i j)
    (hShift : ∀ i j, shifts i j ⊆ blockPartShifts n i j) (B : ℕ)
    (hSupply : ∀ M : SignedMenu n, signedMenuCompatible M shifts →
      ∃ choices : Finset (ZMod n),
        10*B+2*(requestConflicts (univ : Finset (Fin 8)) exceptionalPart shifts).card < choices.card ∧
        ∀ z ∈ choices, ∀ i ∈ signedMenuActive M,
          signedMenuValue M i z ∈ raw (signedMenuPart M i))
    (charges : List (PathCharge n)) (start : CyclicParts n)
    (hBudget : (pathRepairBan raw start).card+8*charges.length ≤ B) :
    ∃ A : CyclicParts n, PathRepairSequence charges start A ∧
      (pathRepairBan raw A).card ≤ (pathRepairBan raw start).card+8*charges.length ∧
      pathResidualSum (A 0) (A 1) (A 2) = pathResidualSum (start 0) (start 1) (start 2)-(charges.map PathCharge.amount).sum := by
  induction charges generalizing start with
  | nil => exact ⟨start,PathRepairSequence.done start,by simp,by simp⟩
  | cons q tail ih =>
    let F := pathRepairBan raw start
    have hStart : F.card ≤ B := by simp only [F,List.length_cons] at hBudget ⊢; omega
    have hFresh (i : Fin 3) {z : ZMod n} (hz : z ∈ raw i \ F) : z ∈ start i := by
      fin_cases i <;> simp only [F,pathRepairBan,mem_sdiff,mem_union,not_or] at hz
      · by_contra h; exact hz.2.1.1 ⟨hz.1,h⟩
      · by_contra h; exact hz.2.1.2 ⟨hz.1,h⟩
      · by_contra h; exact hz.2.2 ⟨hz.1,h⟩
    obtain ⟨x,t,hx,ht,hte,y,hDistinct,hInside,hValue⟩ := place_exceptional_path_from_catalogue raw F
      q.first q.phase q.phase_nontrivial q.phase_ne_two q.phase_ne_neg_two shifts hZero hShift
      (fun M hM => by
        obtain ⟨choices,hCount,hVal⟩ := hSupply M hM
        exact ⟨choices,(Nat.add_le_add_right (Nat.mul_le_mul_left 10 hStart) _).trans_lt hCount,hVal⟩)
    have hY : Function.Injective (exceptionalInterior x q.first t q.phase 2) := by
      intro u v he
      apply hDistinct
      rw [hValue,hValue]
      exact he
    have hInner (j : Fin 5) : exceptionalInterior x q.first t q.phase 2 j ∈ start 1 := by
      rw [exceptionalInterior,← hValue]
      exact hFresh 1 (hInside j)
    let next := pathRepairLeft ((start 0).erase x) (start 1 \ univ.image (exceptionalInterior x q.first t q.phase 2))
      (start 2 \ {t,t+q.phase})
    have hStep : (pathRepairBan raw next).card ≤ F.card+8 := ban_card_after_path raw start x t q
    have hStepRoom : (pathRepairBan raw next).card+8*tail.length ≤ B := by
      simp only [List.length_cons] at hBudget
      change F.card+8*(tail.length+1) ≤ B at hBudget
      omega
    obtain ⟨A,hSeq,hBound,hResid⟩ := ih next hStepRoom
    have hPhase : q.phase ≠ 0 := fun h => q.phase_nontrivial (by rw [h,nsmul_zero])
    have hBalance : pathResidualSum (next 0) (next 1) (next 2)=
        pathResidualSum (start 0) (start 1) (start 2)-q.amount :=
      exceptional_path_residual_sum (start 0) (start 1) (start 2) x q.first t q.phase 2
        (hFresh 0 hx) (hFresh 2 ht) (hFresh 2 hte) hPhase hY hInner
    refine ⟨A,PathRepairSequence.take q tail start A x t (hFresh 0 hx) (hFresh 2 ht) (hFresh 2 hte) hY hInner hSeq,?_,?_⟩
    · simp only [List.length_cons]
      change (pathRepairBan raw A).card ≤ F.card+8*(tail.length+1)
      omega
    · rw [hResid,hBalance,List.map_cons,List.sum_cons]
      abel

end

end HarmoniousTrees.CompactDense
