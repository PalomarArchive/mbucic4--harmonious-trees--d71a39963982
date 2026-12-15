module

public import HarmoniousTrees.Compact.ProviderSlots
public import HarmoniousTrees.Compact.EndpointExtensions

@[expose] public section

/-! Instantiate the return paths using the actual allocated digit batches,
with either a fixed starting site or an excluded provider's doubled site. -/

namespace HarmoniousTrees.Compact

inductive ReturnStart (Batch : Type*) where
  | fixed (value : ℤ)
  | doubled (batch : Batch) (sign : ℤ) (shifted : Bool)

namespace ReturnStart

variable {Batch : Type*} [DecidableEq Batch]

def form (digit : Batch → ℤ) : ReturnStart Batch → AffineForm Batch ℤ
  | .fixed z => ⟨0, z⟩
  | .doubled b s t => providerForm digit b (2 * s) t 0

abbrev avoids (start : ReturnStart Batch) (batch : Batch) : Prop :=
  match start with
  | .fixed _ => True
  | .doubled b _ _ => batch ≠ b

theorem coeff_even (start : ReturnStart Batch) (digit : Batch → ℤ) (b : Batch) :
    (start.form digit).coeff b % 2 = 0 := by
  cases start with
  | fixed _ => rfl
  | doubled b s t => exact double_providerForm_coeff_even b _ s t 0 digit

theorem coeff_zero (start : ReturnStart Batch) (digit : Batch → ℤ) {b : Batch}
    (h : start.avoids b) : (start.form digit).coeff b = 0 := by
  cases start with
  | fixed _ => rfl
  | doubled _ s t => exact double_providerForm_coeff_zero _ b s t 0 digit h

end ReturnStart

namespace ProviderAllocation

variable {R V P : Type*} [DecidableEq R] [DecidableEq V] [DecidableEq P]
variable {requests : Finset R} {shift : R → ℕ} {B Q M : ℕ}
variable {providers : Finset P} {starts : R → Finset V} {exclude : V → Finset P}
variable (allocation : ProviderAllocation requests shift B Q M providers starts exclude)

noncomputable def returnPath {m : ℕ} (r : requests) (start : ReturnStart (allocation.Batch m))
    (orientation : ℤ) (hUnit : orientation = 1 ∨ orientation = -1)
    (hM : 0 < M) (hMQ : M ≤ Q) (hShift : shift r.val ≤ 2 * Q)
    (hFirst : start.avoids (allocation.batchFor r true))
    (hSecond : start.avoids (allocation.batchFor r false)) : TwoDigitPath (allocation.batchDigit (m := m)) where
  start := start.form allocation.batchDigit
  orientation := orientation
  orientation_unit := hUnit
  first := allocation.batchFor r true
  second := allocation.batchFor r false
  first_pos := by
    rw [allocation.batchFor_eq_digit]
    have h := (digit_bounds hM hMQ hShift).1
    change 0 < positiveDigit Q M (shift r.val)
    omega
  second_neg := by
    rw [allocation.batchFor_eq_digit]
    have h := (digit_bounds hM hMQ hShift).2.2.2
    change negativeDigit Q M (shift r.val) < 0
    omega
  start_even := start.coeff_even _
  start_first_zero := start.coeff_zero _ hFirst
  start_second_zero := start.coeff_zero _ hSecond

theorem returnPath_finish {m : ℕ} (r : requests) (start : ReturnStart (allocation.Batch m))
    (orientation : ℤ) (hUnit : orientation = 1 ∨ orientation = -1)
    (hM : 0 < M) (hMQ : M ≤ Q) (hShift : shift r.val ≤ 2 * Q)
    (hFirst : start.avoids (allocation.batchFor r true))
    (hSecond : start.avoids (allocation.batchFor r false)) :
    (allocation.returnPath r start orientation hUnit hM hMQ hShift hFirst hSecond).finish =
      ⟨(start.form allocation.batchDigit).coeff, (start.form allocation.batchDigit).constant + orientation * (shift r.val : ℤ)⟩ := by
  simp only [returnPath, TwoDigitPath.finish, batchFor_eq_digit]
  have hEq : digitOccurrence Q M shift (r.val, true) + digitOccurrence Q M shift (r.val, false) =
      (shift r.val : ℤ) := by simp [digitOccurrence, negativeDigit]
  rw [hEq]

theorem returnPath_fixed_finish {m : ℕ} (r : requests) (start : ℤ) (orientation : ℤ)
    (hUnit : orientation = 1 ∨ orientation = -1) (hM : 0 < M) (hMQ : M ≤ Q) (hShift : shift r.val ≤ 2 * Q) :
    (allocation.returnPath (m := m) r (.fixed start) orientation hUnit hM hMQ hShift trivial trivial).finish =
      ((EarlierSite.constant (start + orientation * (shift r.val : ℤ))).form allocation.batchDigit) := by
  rw [returnPath_finish]
  rfl

theorem returnPath_doubled_finish {m : ℕ} (r : requests) (b : allocation.Batch m) (sign : ℤ) (shifted : Bool)
    (orientation : ℤ) (hUnit : orientation = 1 ∨ orientation = -1)
    (hM : 0 < M) (hMQ : M ≤ Q) (hShift : shift r.val ≤ 2 * Q)
    (hFirst : allocation.batchFor r true ≠ b) (hSecond : allocation.batchFor r false ≠ b) :
    (allocation.returnPath r (.doubled b sign shifted) orientation hUnit hM hMQ hShift hFirst hSecond).finish =
      (EarlierSite.provider b (2 * sign) shifted (orientation * (shift r.val : ℤ))).form allocation.batchDigit := by
  rw [returnPath_finish]
  apply AffineForm.ext
  · rfl
  · cases shifted <;> simp [ReturnStart.form, EarlierSite.form, providerForm, singleAxis] <;> ring

theorem CompleteSlots.doubled_avoids {m : ℕ} (slots : allocation.CompleteSlots m)
    (r : requests) (side : Bool) {x : V} (hx : x ∈ starts r.val) (p : providers)
    (hp : p.val ∈ exclude x) (sign : ℤ) :
    (ReturnStart.doubled (slots.pairAt.symm p).1 sign (slots.pairAt.symm p).2).avoids
      (allocation.batchFor r side) :=
  (CompleteSlots.batch_ne_of_excluded allocation slots r side hx p hp).symm

end ProviderAllocation

end HarmoniousTrees.Compact
