module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Extend the least missing colour downwards by all unmatched positive shifts. -/

namespace HarmoniousTrees.Compact

def positiveChain : ℤ → List ℤ → List (ℤ × ℤ)
  | _, [] => []
  | top, shift :: rest => (top - shift, top) :: positiveChain (top - shift) rest

theorem positiveChain_shifts (top : ℤ) (shifts : List ℤ) :
    (positiveChain top shifts).map (fun a => a.2 - a.1) = shifts := by
  induction shifts generalizing top with
  | nil => rfl
  | cons a rest ih => simp [positiveChain, ih]

theorem positiveChain_balanced (top : ℤ) (shifts : List ℤ) :
    ((top - shifts.sum) :: (positiveChain top shifts).map Prod.snd).Perm
      (top :: (positiveChain top shifts).map Prod.fst) := by
  induction shifts generalizing top with
  | nil => simp [positiveChain]
  | cons a rest ih =>
    let bottom := top - (a :: rest).sum
    let tail := positiveChain (top - a) rest
    have hEq : bottom = top - a - rest.sum := by simp [bottom]; ring
    change (bottom :: top :: tail.map Prod.snd).Perm (top :: (top - a) :: tail.map Prod.fst)
    have hSwap := List.Perm.swap top bottom (tail.map Prod.snd)
    exact hSwap.trans ((hEq ▸ ih (top - a)).cons top)

theorem positiveChain_bounds (top : ℤ) (shifts : List ℤ) (hPos : ∀ a ∈ shifts, 0 < a) :
    ((positiveChain top shifts).map Prod.fst).Nodup ∧ ((positiveChain top shifts).map Prod.snd).Nodup ∧
    ∀ a ∈ positiveChain top shifts, a.1 ∈ Set.Ico (top - shifts.sum) top ∧
      a.2 ∈ Set.Ioc (top - shifts.sum) top := by
  induction shifts generalizing top with
  | nil => simp [positiveChain]
  | cons s shifts ih =>
    let tail := positiveChain (top - s) shifts
    obtain ⟨hRows, hCols, hBounds⟩ := ih (top - s) (fun a ha => hPos a (List.mem_cons_of_mem _ ha))
    have hS := hPos s List.mem_cons_self
    have hSum : 0 ≤ shifts.sum := List.sum_nonneg (fun a ha => (hPos a (List.mem_cons_of_mem _ ha)).le)
    change (((top - s, top) :: tail).map Prod.fst).Nodup ∧ (((top - s, top) :: tail).map Prod.snd).Nodup ∧ _
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨⟨?_, hRows⟩, ⟨?_, hCols⟩, fun a ha => ?_⟩
    · intro ha
      obtain ⟨a, ha, he⟩ := List.mem_map.mp ha
      have hu := (hBounds a ha).1.2
      omega
    · intro ha
      obtain ⟨a, ha, he⟩ := List.mem_map.mp ha
      have hu := (hBounds a ha).2.2
      omega
    · change a ∈ (top - s, top) :: tail at ha
      simp only [List.sum_cons]
      rcases List.mem_cons.mp ha with he | ha
      · subst a
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, le_rfl⟩⟩
      · have hh := hBounds a ha
        exact ⟨⟨by have := hh.1.1; omega, by have := hh.1.2; omega⟩,
          ⟨by have := hh.2.1; omega, by have := hh.2.2; omega⟩⟩

end HarmoniousTrees.Compact
