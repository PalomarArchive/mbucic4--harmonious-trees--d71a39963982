module

public import HarmoniousTrees.CubeTransfers

@[expose] public section

open Finset
open scoped BigOperators

namespace HarmoniousTrees.ReserveMarking

/-- A finite supply can be marked with disjoint classes of prescribed sizes
whenever the total demand fits in the supply. -/
theorem exists_marks {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (demand : ι → ℕ) (hTotal : (∑ i, demand i) ≤ Fintype.card V) :
    ∃ mark : V → Option ι, ∀ i, (univ.filter fun v => mark v = some i).card = demand i := by
  classical
  let Slots := Σ i, Fin (demand i)
  have hSlots : Fintype.card Slots ≤ Fintype.card V := by
    simpa only [Slots, Fintype.card_sigma, Fintype.card_fin] using hTotal
  obtain ⟨place⟩ := Function.Embedding.nonempty_of_card_le hSlots
  let mark (v : V) : Option ι :=
    if hv : ∃ slot, place slot = v then some hv.choose.1 else none
  have hMarkPlace (i : ι) (j : Fin (demand i)) : mark (place ⟨i, j⟩) = some i := by
    have hFound : ∃ slot, place slot = place ⟨i, j⟩ := ⟨⟨i, j⟩, rfl⟩
    simp only [mark, dite_eq_left hFound]
    rw [place.injective hFound.choose_spec]
  refine ⟨mark, fun i => ?_⟩
  let placeClass : Fin (demand i) ↪ V :=
    ⟨fun j => place ⟨i, j⟩, fun j k he =>
      Fin.ext (congrArg (fun slot : Slots => slot.2.val) (place.injective he))⟩
  have hFibre : (univ.filter fun v => mark v = some i) = univ.map placeClass := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hMark
      by_cases hFound : ∃ slot, place slot = v
      · let slot := hFound.choose
        have hPlace : place slot = v := hFound.choose_spec
        have hIndex : slot.1 = i := by
          simpa only [mark, dite_eq_left hFound, Option.some.injEq] using hMark
        rcases slot with ⟨a, j⟩
        change a = i at hIndex
        subst a
        exact ⟨j, hPlace⟩
      · simp [mark, hFound] at hMark
    · rintro ⟨j, rfl⟩
      exact hMarkPlace i j
  rw [hFibre, card_map, card_univ, Fintype.card_fin]

theorem card_cube (dimension : ℕ) : Fintype.card (CubeTransfers.Cube dimension) = 2 ^ dimension := by
  induction dimension with
  | zero => simp [CubeTransfers.Cube]
  | succ n ih =>
    change Fintype.card (Bool × CubeTransfers.Cube n) = 2 ^ (n + 1)
    rw [Fintype.card_prod, Fintype.card_bool, ih, pow_succ']

theorem exists_marks_for_signed_load {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (load : ι → ℤ) (hTotal : (∑ i, (load i).natAbs) ≤ Fintype.card V) :
    ∃ mark : V → Option ι, ∀ i, |load i| = ((univ.filter fun v => mark v = some i).card : ℤ) := by
  obtain ⟨mark, hCount⟩ := exists_marks (V := V) (fun i => (load i).natAbs) hTotal
  refine ⟨mark, fun i => ?_⟩
  rw [hCount]
  exact (Int.natCast_natAbs (load i)).symm

end HarmoniousTrees.ReserveMarking
