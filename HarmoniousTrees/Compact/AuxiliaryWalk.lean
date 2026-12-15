module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic

@[expose] public section

/-! The auxiliary walk pairing each remaining core arrow with a disjoint
opposite displacement. Negative shifts use two guard leaves. -/

namespace HarmoniousTrees.Compact

structure AuxiliaryBlock where
  source : ℤ
  target : ℤ
  low : ℤ
  intermediates : List ℤ

def walkBlock (guard current shift : ℤ) : AuxiliaryBlock :=
  if shift < 0 then
    ⟨current - guard, current - guard - shift, current - 2 * guard - shift,
      [current - guard, current - guard - shift, current - 2 * guard - shift]⟩
  else ⟨current, current - shift, current - shift, [current - shift]⟩

def AllowedShift (guard shift : ℤ) : Prop := shift ≠ 0 ∧ -guard < shift

theorem walkBlock_spec {guard current shift : ℤ} (hGuard : 0 < guard) (hShift : AllowedShift guard shift) :
    let b := walkBlock guard current shift
    b.target - b.source = -shift ∧ b.low < b.source ∧ b.low ≤ b.target ∧
    b.source ≤ current ∧ b.target < current ∧ b.intermediates.Nodup ∧
    ∀ t ∈ b.intermediates, b.low ≤ t ∧ t < current := by
  obtain ⟨hShiftNZ, hBound⟩ := hShift
  by_cases hs : shift < 0
  · simp [walkBlock, hs]
    omega
  · simp [walkBlock, hs]
    omega

def auxiliaryBlocks (guard : ℤ) : ℤ → List ℤ → List AuxiliaryBlock
  | _, [] => []
  | current, shift :: shifts =>
    let b := walkBlock guard current shift
    b :: auxiliaryBlocks guard b.low shifts

def auxiliaryTrace (guard : ℤ) : ℤ → List ℤ → List ℤ
  | _, [] => []
  | current, shift :: shifts =>
    let b := walkBlock guard current shift
    b.intermediates ++ auxiliaryTrace guard b.low shifts

def walkFinish (guard : ℤ) : ℤ → List ℤ → ℤ
  | current, [] => current
  | current, shift :: shifts => walkFinish guard (walkBlock guard current shift).low shifts

theorem auxiliaryTrace_length_le (guard current : ℤ) (shifts : List ℤ) :
    (auxiliaryTrace guard current shifts).length ≤ 3 * shifts.length := by
  induction shifts generalizing current with
  | nil => simp [auxiliaryTrace]
  | cons shift shifts ih =>
    have h := ih (walkBlock guard current shift).low
    by_cases hs : shift < 0 <;> simp [auxiliaryTrace, walkBlock, hs] at h ⊢ <;> omega

theorem walkFinish_eq (guard current : ℤ) (shifts : List ℤ) :
    walkFinish guard current shifts = current - shifts.sum -
      2 * guard * (shifts.countP (fun shift => decide (shift < 0)) : ℕ) := by
  induction shifts generalizing current with
  | nil => simp [walkFinish]
  | cons shift shifts ih =>
    rw [walkFinish, ih]
    by_cases hs : shift < 0 <;> simp [walkBlock, hs, Nat.cast_add] <;> ring

theorem auxiliary_blocks_disjoint {guard : ℤ} (hGuard : 0 < guard) (current : ℤ) (shifts : List ℤ)
    (hShifts : ∀ d ∈ shifts, AllowedShift guard d) :
    let blocks := auxiliaryBlocks guard current shifts
    (blocks.map AuxiliaryBlock.source).Nodup ∧ (blocks.map AuxiliaryBlock.target).Nodup ∧
    ∀ b ∈ blocks, b.source ≤ current ∧ b.target < current := by
  induction shifts generalizing current with
  | nil => simp [auxiliaryBlocks]
  | cons shift shifts ih =>
    let first := walkBlock guard current shift
    let rest := auxiliaryBlocks guard first.low shifts
    have hFirst : first.target - first.source = -shift ∧ first.low < first.source ∧ first.low ≤ first.target ∧
        first.source ≤ current ∧ first.target < current ∧ first.intermediates.Nodup ∧
        ∀ t ∈ first.intermediates, first.low ≤ t ∧ t < current :=
      walkBlock_spec hGuard (hShifts shift (List.mem_cons_self ..))
    have hRest : (rest.map AuxiliaryBlock.source).Nodup ∧ (rest.map AuxiliaryBlock.target).Nodup ∧
        ∀ b ∈ rest, b.source ≤ first.low ∧ b.target < first.low :=
      ih first.low (fun d hd => hShifts d (List.mem_cons_of_mem _ hd))
    change ((first :: rest).map AuxiliaryBlock.source).Nodup ∧
      ((first :: rest).map AuxiliaryBlock.target).Nodup ∧ _
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨⟨?_, hRest.1⟩, ⟨?_, hRest.2.1⟩, ?_⟩
    · intro h
      obtain ⟨b, hb, he⟩ := List.mem_map.mp h
      have hLow := (hRest.2.2 b hb).1
      omega
    · intro h
      obtain ⟨b, hb, he⟩ := List.mem_map.mp h
      have hLow := (hRest.2.2 b hb).2
      omega
    · intro b hb
      change b ∈ first :: rest at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨hFirst.2.2.2.1, hFirst.2.2.2.2.1⟩
      · have hh := hRest.2.2 b hb
        omega

/-- The physical sites of the auxiliary walk are distinct. Each next block
starts below all sites of the previous block except its last site. -/
theorem auxiliary_trace_disjoint {guard : ℤ} (hGuard : 0 < guard) (current : ℤ) (shifts : List ℤ)
    (hShifts : ∀ d ∈ shifts, AllowedShift guard d) :
    let trace := auxiliaryTrace guard current shifts
    trace.Nodup ∧ walkFinish guard current shifts ≤ current ∧
      ∀ t ∈ trace, walkFinish guard current shifts ≤ t ∧ t < current := by
  induction shifts generalizing current with
  | nil => simp [auxiliaryTrace, walkFinish]
  | cons shift shifts ih =>
    let first := walkBlock guard current shift
    let rest := auxiliaryTrace guard first.low shifts
    let finish := walkFinish guard first.low shifts
    have hFirst : first.target - first.source = -shift ∧ first.low < first.source ∧ first.low ≤ first.target ∧
        first.source ≤ current ∧ first.target < current ∧ first.intermediates.Nodup ∧
        ∀ t ∈ first.intermediates, first.low ≤ t ∧ t < current :=
      walkBlock_spec hGuard (hShifts shift (List.mem_cons_self ..))
    have hLow : first.low < current := hFirst.2.1.trans_le hFirst.2.2.2.1
    have hRest : rest.Nodup ∧ finish ≤ first.low ∧ ∀ t ∈ rest, finish ≤ t ∧ t < first.low :=
      ih first.low (fun d hd => hShifts d (List.mem_cons_of_mem _ hd))
    change (first.intermediates ++ rest).Nodup ∧ finish ≤ current ∧
      ∀ t ∈ first.intermediates ++ rest, finish ≤ t ∧ t < current
    refine ⟨List.nodup_append.mpr ⟨hFirst.2.2.2.2.2.1, hRest.1, ?_⟩, hRest.2.1.trans hLow.le, ?_⟩
    · intro a ha b hb he
      have hA := (hFirst.2.2.2.2.2.2 a ha).1
      have hB := (hRest.2.2 b hb).2
      omega
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨hLower, hUpper⟩ := hFirst.2.2.2.2.2.2 t ht
        exact ⟨hRest.2.1.trans hLower, hUpper⟩
      · obtain ⟨hLower, hUpper⟩ := hRest.2.2 t ht
        exact ⟨hLower, hUpper.trans hLow⟩

/-- The inputs to each block, keeping the original unmatched shift and the
current walk site at which it is processed. -/
def auxiliaryEntries (guard : ℤ) : ℤ → List ℤ → List (ℤ × ℤ)
  | _, [] => []
  | current, shift :: shifts => (current, shift) :: auxiliaryEntries guard (walkBlock guard current shift).low shifts

@[simp] theorem auxiliaryEntries_shifts (guard current : ℤ) (shifts : List ℤ) :
    (auxiliaryEntries guard current shifts).map Prod.snd = shifts := by
  induction shifts generalizing current with
  | nil => rfl
  | cons shift shifts ih => simp [auxiliaryEntries, ih]

theorem auxiliaryEntries_blocks (guard current : ℤ) (shifts : List ℤ) :
    (auxiliaryEntries guard current shifts).map (fun a => walkBlock guard a.1 a.2) = auxiliaryBlocks guard current shifts := by
  induction shifts generalizing current with
  | nil => rfl
  | cons shift shifts ih => simp [auxiliaryEntries, auxiliaryBlocks, ih]

theorem auxiliaryEntries_distinct {guard : ℤ} (hGuard : 0 < guard) (current : ℤ) (shifts : List ℤ)
    (hShifts : ∀ d ∈ shifts, AllowedShift guard d) :
    ((auxiliaryEntries guard current shifts).map Prod.fst).Nodup ∧
      ∀ e ∈ auxiliaryEntries guard current shifts,
        let block := walkBlock guard e.1 e.2
        e.1 ≤ current ∧ walkFinish guard current shifts ≤ block.low ∧ block.source ≤ current ∧ block.target < current := by
  induction shifts generalizing current with
  | nil => simp [auxiliaryEntries]
  | cons shift shifts ih =>
    let first := walkBlock guard current shift
    let rest := auxiliaryEntries guard first.low shifts
    let finish := walkFinish guard first.low shifts
    have hTail : ∀ d ∈ shifts, AllowedShift guard d := fun d hd => hShifts d (List.mem_cons_of_mem _ hd)
    have hFirst := walkBlock_spec (current := current) hGuard (hShifts shift (List.mem_cons_self ..))
    have hLow : first.low < current := hFirst.2.1.trans_le hFirst.2.2.2.1
    have hEnd : finish ≤ first.low := (auxiliary_trace_disjoint hGuard first.low shifts hTail).2.1
    have hRest := ih first.low hTail
    change (current :: rest.map Prod.fst).Nodup ∧ ∀ e ∈ (current, shift) :: rest,
      e.1 ≤ current ∧ finish ≤ (walkBlock guard e.1 e.2).low ∧ (walkBlock guard e.1 e.2).source ≤ current ∧
        (walkBlock guard e.1 e.2).target < current
    refine ⟨List.nodup_cons.mpr ⟨?_, hRest.1⟩, ?_⟩
    · intro hMem
      obtain ⟨e, he, hEq⟩ := List.mem_map.mp hMem
      exact (hLow.not_ge (hEq ▸ (hRest.2 e he).1))
    · intro e he
      rcases List.mem_cons.mp he with rfl | hr
      · exact ⟨le_rfl, hEnd, hFirst.2.2.2.1, hFirst.2.2.2.2.1⟩
      · have hh := hRest.2 e hr
        exact ⟨hh.1.trans hLow.le, hh.2.1, hh.2.2.1.trans hLow.le, hh.2.2.2.trans hLow⟩

theorem auxiliaryEntries_endpoints (guard current : ℤ) (shifts : List ℤ) (e : ℤ × ℤ)
    (hEntry : e ∈ auxiliaryEntries guard current shifts) :
    let b := walkBlock guard e.1 e.2
    b.source ∈ current :: auxiliaryTrace guard current shifts ∧ b.target ∈ current :: auxiliaryTrace guard current shifts := by
  induction shifts generalizing current with
  | nil => simp [auxiliaryEntries] at hEntry
  | cons shift shifts ih =>
    let first := walkBlock guard current shift
    let trail := auxiliaryTrace guard first.low shifts
    have hLow : first.low ∈ first.intermediates := by
      by_cases h : shift < 0 <;> simp [first, walkBlock, h]
    change e ∈ (current, shift) :: auxiliaryEntries guard first.low shifts at hEntry
    change (walkBlock guard e.1 e.2).source ∈ current :: (first.intermediates ++ trail) ∧
      (walkBlock guard e.1 e.2).target ∈ current :: (first.intermediates ++ trail)
    rcases List.mem_cons.mp hEntry with rfl | hRest
    · by_cases h : shift < 0 <;> simp [first, walkBlock, h]
    · have hRestIn := ih first.low hRest
      have hTransfer (x : ℤ) (hx : x ∈ first.low :: trail) : x ∈ current :: (first.intermediates ++ trail) := by
        apply List.mem_cons_of_mem
        rcases List.mem_cons.mp hx with rfl | ht
        · exact List.mem_append_left _ hLow
        · exact List.mem_append_right _ ht
      exact ⟨hTransfer _ hRestIn.1, hTransfer _ hRestIn.2⟩

end HarmoniousTrees.Compact
