module

public import HarmoniousTrees.Compact.AuxiliaryWalk
public import HarmoniousTrees.Compact.LeafRoutes

@[expose] public section

/-! The auxiliary walk is traversed in reverse, with a return path replacing
each of its unmatched steps and with guard leaves retained. -/

namespace HarmoniousTrees.Compact

def auxiliaryBlockReturn (guard current shift : ℤ) (inside : List ℤ) : LeafRoute :=
  let b := walkBlock guard current shift
  if shift < 0 then ⟨b.low, current, b.target :: inside ++ [b.source]⟩
  else ⟨b.low, current, inside⟩

@[simp] theorem auxiliaryBlockReturn_source (guard current shift : ℤ) (inside : List ℤ) :
    (auxiliaryBlockReturn guard current shift inside).source = (walkBlock guard current shift).low := by
  simp only [auxiliaryBlockReturn]
  split <;> rfl

@[simp] theorem auxiliaryBlockReturn_target (guard current shift : ℤ) (inside : List ℤ) :
    (auxiliaryBlockReturn guard current shift inside).target = current := by
  simp only [auxiliaryBlockReturn]
  split <;> rfl

theorem auxiliaryBlockReturn_inventory (guard current shift : ℤ) (inside : List ℤ) :
    let b := walkBlock guard current shift
    (b.low :: (auxiliaryBlockReturn guard current shift inside).interior).Perm (b.intermediates ++ inside) := by
  by_cases h : shift < 0
  · simp only [auxiliaryBlockReturn, walkBlock, h, ite_true]
    let s := current - guard
    let t := current - guard - shift
    let l := current - 2 * guard - shift
    exact (List.perm_append_singleton s inside |>.cons t |>.cons l).trans
      ((List.Perm.swap t l (s :: inside)).trans
        (((List.Perm.swap s l inside).cons t).trans (List.Perm.swap s t (l :: inside))))
  · simp [auxiliaryBlockReturn, walkBlock, h]

theorem auxiliaryBlockReturn_arrows (guard current shift : ℤ) (inside : List ℤ) :
    let b := walkBlock guard current shift
    let a : LeafRoute := ⟨b.target, b.source, inside⟩
    (auxiliaryBlockReturn guard current shift inside).arrows =
      if shift < 0 then (b.low, b.target) :: a.arrows ++ [(b.source, current)] else a.arrows := by
  by_cases h : shift < 0
  · simp only [auxiliaryBlockReturn, walkBlock, h, ite_true]
    let lo := current - 2 * guard - shift
    let t := current - guard - shift
    let s := current - guard
    let p : LeafRoute := ⟨t, s, inside⟩
    have hLeft := LeafRoute.join_arrows (LeafRoute.direct lo t) p rfl
    have hRight := LeafRoute.join_arrows ((LeafRoute.direct lo t).join p) (LeafRoute.direct s current) rfl
    rw [hLeft, LeafRoute.direct_arrows, LeafRoute.direct_arrows] at hRight
    exact hRight
  · simp [auxiliaryBlockReturn, walkBlock, h]

def auxiliaryBlockDemand (guard current shift : ℤ) (inside : List ℤ) : List ℤ :=
  let b := walkBlock guard current shift
  (LeafRoute.mk b.target b.source inside).arrows.map (fun a => a.2 - a.1) ++
    if shift < 0 then [guard, guard] else []

theorem auxiliaryBlockReturn_shifts (guard current shift : ℤ) (inside : List ℤ) :
    ((auxiliaryBlockReturn guard current shift inside).arrows.map (fun a => a.2 - a.1)).Perm
      (auxiliaryBlockDemand guard current shift inside) := by
  by_cases h : shift < 0
  · let b := walkBlock guard current shift
    have hLeft : b.target - b.low = guard := by simp [b, walkBlock, h] <;> ring
    have hRight : current - b.source = guard := by simp [b, walkBlock, h]
    rw [auxiliaryBlockReturn_arrows]
    simp only [auxiliaryBlockDemand, h, ite_true, List.map_append, List.map_cons, List.map_nil]
    change ((b.target - b.low) :: (LeafRoute.mk b.target b.source inside).arrows.map (fun a => a.2 - a.1) ++
      [current - b.source]).Perm _
    rw [hLeft, hRight]
    exact List.perm_middle.symm
  · simp [auxiliaryBlockReturn_arrows, auxiliaryBlockDemand, h]

def auxiliaryReturn (guard : ℤ) (inside : ℤ → ℤ → List ℤ) (tail : LeafRoute) :
    ℤ → List ℤ → LeafRoute
  | _, [] => tail
  | current, shift :: shifts =>
    let b := walkBlock guard current shift
    (auxiliaryReturn guard inside tail b.low shifts).join (auxiliaryBlockReturn guard current shift (inside current shift))

def auxiliaryReturnSites (guard : ℤ) (inside : ℤ → ℤ → List ℤ) : ℤ → List ℤ → List ℤ
  | _, [] => []
  | current, shift :: shifts =>
    let b := walkBlock guard current shift
    inside current shift ++ auxiliaryReturnSites guard inside b.low shifts

def auxiliaryReturnDemand (guard : ℤ) (inside : ℤ → ℤ → List ℤ) : ℤ → List ℤ → List ℤ
  | _, [] => []
  | current, shift :: shifts =>
    let b := walkBlock guard current shift
    auxiliaryBlockDemand guard current shift (inside current shift) ++ auxiliaryReturnDemand guard inside b.low shifts

def auxiliaryPureReturnDemand (guard : ℤ) (inside : ℤ → ℤ → List ℤ) : ℤ → List ℤ → List ℤ
  | _, [] => []
  | current, shift :: shifts =>
    let b := walkBlock guard current shift
    (LeafRoute.mk b.target b.source (inside current shift)).arrows.map (fun a => a.2 - a.1) ++
      auxiliaryPureReturnDemand guard inside b.low shifts

theorem auxiliaryReturnSites_eq_flatMap (guard : ℤ) (inside : ℤ → ℤ → List ℤ) (current : ℤ) (shifts : List ℤ) :
    auxiliaryReturnSites guard inside current shifts =
      (auxiliaryEntries guard current shifts).flatMap (fun a => inside a.1 a.2) := by
  induction shifts generalizing current with
  | nil => rfl
  | cons shift shifts ih => simp [auxiliaryReturnSites, auxiliaryEntries, ih]

theorem auxiliaryPureReturnDemand_eq_flatMap (guard : ℤ) (inside : ℤ → ℤ → List ℤ) (current : ℤ) (shifts : List ℤ) :
    auxiliaryPureReturnDemand guard inside current shifts = (auxiliaryEntries guard current shifts).flatMap (fun a =>
      let b := walkBlock guard a.1 a.2
      (LeafRoute.mk b.target b.source (inside a.1 a.2)).arrows.map (fun c => c.2 - c.1)) := by
  induction shifts generalizing current with
  | nil => rfl
  | cons shift shifts ih => simp [auxiliaryPureReturnDemand, auxiliaryEntries, ih]

theorem auxiliaryReturnDemand_inventory (guard : ℤ) (inside : ℤ → ℤ → List ℤ) (current : ℤ) (shifts : List ℤ) :
    (auxiliaryReturnDemand guard inside current shifts).Perm
      (auxiliaryPureReturnDemand guard inside current shifts ++
        List.replicate (2 * shifts.countP (fun d => decide (d < 0))) guard) := by
  induction shifts generalizing current with
  | nil => simp [auxiliaryReturnDemand, auxiliaryPureReturnDemand]
  | cons shift shifts ih =>
    let b := walkBlock guard current shift
    let first := (LeafRoute.mk b.target b.source (inside current shift)).arrows.map (fun a => a.2 - a.1)
    let tail := auxiliaryPureReturnDemand guard inside b.low shifts
    let n := 2 * shifts.countP (fun d => decide (d < 0))
    change ((first ++ (if shift < 0 then [guard, guard] else [])) ++ auxiliaryReturnDemand guard inside b.low shifts).Perm
      ((first ++ tail) ++ List.replicate (2 * (shift :: shifts).countP (fun d => decide (d < 0))) guard)
    refine ((ih b.low).append_left _).trans ?_
    by_cases h : shift < 0
    · have hCount : 2 * (shift :: shifts).countP (fun d => decide (d < 0)) = 2 + n := by
        simp [h, n, Nat.mul_add, Nat.add_comm]
      rw [hCount, List.replicate_add, ite_eq_left h]
      simp only [List.append_assoc]
      exact (List.perm_append_comm_assoc [guard, guard] tail (List.replicate n guard)).append_left first
    · have hCount : 2 * (shift :: shifts).countP (fun d => decide (d < 0)) = n := by simp [h, n]
      rw [hCount, ite_eq_right h, List.append_nil, List.append_assoc]

@[simp] theorem auxiliaryReturn_source (guard : ℤ) (inside : ℤ → ℤ → List ℤ) (tail : LeafRoute)
    (current : ℤ) (shifts : List ℤ) : (auxiliaryReturn guard inside tail current shifts).source = tail.source := by
  induction shifts generalizing current with
  | nil => rfl
  | cons shift shifts ih => simpa only [auxiliaryReturn, LeafRoute.join] using ih (walkBlock guard current shift).low

theorem auxiliaryReturn_target (guard : ℤ) (inside : ℤ → ℤ → List ℤ) (tail : LeafRoute)
    (current : ℤ) (shifts : List ℤ) (ht : tail.target = walkFinish guard current shifts) :
    (auxiliaryReturn guard inside tail current shifts).target = current := by
  cases shifts with
  | nil => exact ht
  | cons shift shifts => simp only [auxiliaryReturn, LeafRoute.join, auxiliaryBlockReturn_target]

theorem auxiliaryReturn_shifts (guard : ℤ) (inside : ℤ → ℤ → List ℤ) (tail : LeafRoute)
    (current : ℤ) (shifts : List ℤ) (ht : tail.target = walkFinish guard current shifts) :
    ((auxiliaryReturn guard inside tail current shifts).arrows.map (fun a => a.2 - a.1)).Perm
      (tail.arrows.map (fun a => a.2 - a.1) ++ auxiliaryReturnDemand guard inside current shifts) := by
  induction shifts generalizing current with
  | nil => simp [auxiliaryReturn, auxiliaryReturnDemand]
  | cons shift shifts ih =>
    let b := walkBlock guard current shift
    let rest := auxiliaryReturn guard inside tail b.low shifts
    let block := auxiliaryBlockReturn guard current shift (inside current shift)
    have hLow : tail.target = walkFinish guard b.low shifts := ht
    have hEnds : rest.target = block.source :=
      (auxiliaryReturn_target guard inside tail b.low shifts hLow).trans
        (auxiliaryBlockReturn_source guard current shift (inside current shift)).symm
    change ((rest.join block).arrows.map (fun a => a.2 - a.1)).Perm _
    rw [LeafRoute.join_arrows rest block hEnds, List.map_append]
    have hBlock := auxiliaryBlockReturn_shifts guard current shift (inside current shift)
    refine ((ih b.low hLow).append hBlock).trans ?_
    simp only [auxiliaryReturnDemand, List.append_assoc]
    exact (List.perm_append_comm).append_left _

theorem auxiliaryReturn_inventory (guard : ℤ) (inside : ℤ → ℤ → List ℤ) (tail : LeafRoute)
    (current : ℤ) (shifts : List ℤ) (ht : tail.target = walkFinish guard current shifts) :
    (auxiliaryReturn guard inside tail current shifts).interior.Perm
      (tail.interior ++ (auxiliaryTrace guard current shifts ++ auxiliaryReturnSites guard inside current shifts)) := by
  induction shifts generalizing current with
  | nil => simp [auxiliaryReturn, auxiliaryTrace, auxiliaryReturnSites]
  | cons shift shifts ih =>
    let b := walkBlock guard current shift
    have hLow : tail.target = walkFinish guard b.low shifts := ht
    have hTarget := auxiliaryReturn_target guard inside tail b.low shifts hLow
    let restTrace := auxiliaryTrace guard b.low shifts
    let restSites := auxiliaryReturnSites guard inside b.low shifts
    let firstSites := inside current shift
    let ret := auxiliaryBlockReturn guard current shift firstSites
    change ((auxiliaryReturn guard inside tail b.low shifts).interior ++
      (auxiliaryReturn guard inside tail b.low shifts).target :: ret.interior).Perm
      (tail.interior ++ ((b.intermediates ++ restTrace) ++ (firstSites ++ restSites)))
    rw [hTarget]
    have hRest := ih b.low hLow
    change (auxiliaryReturn guard inside tail b.low shifts).interior.Perm
      (tail.interior ++ (restTrace ++ restSites)) at hRest
    have hFirst : (b.low :: ret.interior).Perm (b.intermediates ++ firstSites) :=
      auxiliaryBlockReturn_inventory guard current shift firstSites
    refine (hRest.append hFirst).trans ?_
    simp only [List.append_assoc]
    apply List.Perm.append_left
    have hFront : ((restTrace ++ restSites) ++ (b.intermediates ++ firstSites)).Perm
        ((b.intermediates ++ firstSites) ++ (restTrace ++ restSites)) := List.perm_append_comm
    simp only [List.append_assoc] at hFront
    exact hFront.trans ((List.perm_append_comm_assoc firstSites restTrace restSites).append_left _)

/-- A run with `steps + 1` equally spaced arrows, starting at `base`. -/
def straightRun (step : ℤ) : ℤ → ℕ → LeafRoute
  | base, 0 => LeafRoute.direct base (base + step)
  | base, steps + 1 => (LeafRoute.direct base (base + step)).join (straightRun step (base + step) steps)

@[simp] theorem straightRun_source (step base : ℤ) (steps : ℕ) :
    (straightRun step base steps).source = base := by
  cases steps <;> rfl

theorem straightRun_target (step base : ℤ) (steps : ℕ) :
    (straightRun step base steps).target = base + (steps + 1 : ℕ) * step := by
  induction steps generalizing base with
  | zero => simp [straightRun, LeafRoute.direct]
  | succ n ih =>
    change (straightRun step (base + step) n).target = base + (n + 1 + 1 : ℕ) * step
    rw [ih]
    push_cast
    ring

theorem straightRun_shifts (step base : ℤ) (steps : ℕ) :
    ((straightRun step base steps).arrows.map (fun a => a.2 - a.1)) = List.replicate (steps + 1) step := by
  induction steps generalizing base with
  | zero => simp [straightRun]
  | succ n ih =>
    rw [straightRun, LeafRoute.join_arrows _ _ (by simp [LeafRoute.direct]), List.map_append, ih]
    simp [List.replicate_succ]

theorem straightRun_interior {step : ℤ} (hStep : 0 < step) (base : ℤ) (steps : ℕ) :
    (straightRun step base steps).interior.Nodup ∧
      ∀ x ∈ (straightRun step base steps).interior, base < x ∧ x < (straightRun step base steps).target := by
  induction steps generalizing base with
  | zero => simp [straightRun, LeafRoute.direct]
  | succ n ih =>
    have hTail := ih (base + step)
    have hn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
    have hTarget : base + step < (straightRun step (base + step) n).target := by
      rw [straightRun_target]
      exact lt_add_of_pos_right _ (mul_pos (by positivity) hStep)
    change ((base + step) :: (straightRun step (base + step) n).interior).Nodup ∧
      ∀ x ∈ (base + step) :: (straightRun step (base + step) n).interior,
        base < x ∧ x < (straightRun step (base + step) n).target
    refine ⟨List.nodup_cons.mpr ⟨fun h => (lt_irrefl _ ((hTail.2 _ h).1)), hTail.1⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hm
    · exact ⟨by omega, hTarget⟩
    · exact ⟨(by omega : base < base + step).trans (hTail.2 x hm).1, (hTail.2 x hm).2⟩

theorem straightRun_interior_sites (step base : ℤ) (steps : ℕ) (x : ℤ)
    (hx : x ∈ (straightRun step base steps).interior) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ steps ∧ x = base + (i : ℤ) * step := by
  induction steps generalizing base with
  | zero => simp [straightRun, LeafRoute.direct] at hx
  | succ n ih =>
    change x ∈ (base + step) :: (straightRun step (base + step) n).interior at hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact ⟨1, le_rfl, by omega, by simp⟩
    · obtain ⟨i, hi, hb, he⟩ := ih (base + step) h
      refine ⟨i + 1, by omega, by omega, ?_⟩
      rw [he]
      push_cast
      ring

@[simp] theorem straightRun_interior_length (step base : ℤ) (steps : ℕ) :
    (straightRun step base steps).interior.length = steps := by
  induction steps generalizing base with
  | zero => rfl
  | succ n ih =>
    change ((base + step) :: (straightRun step (base + step) n).interior).length = n + 1
    rw [List.length_cons, ih]

end HarmoniousTrees.Compact
