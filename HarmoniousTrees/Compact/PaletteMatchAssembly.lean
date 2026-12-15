module

public import HarmoniousTrees.Compact.PaletteSwitch

@[expose] public section

/-! Count the actual leaves and the displacement of the rounded and reserved entries together. -/

namespace HarmoniousTrees.Compact

open Finset CycleTrades

variable {I G : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G]

omit [AddCommGroup G] in
theorem sum_palette_entry_counts (entries : List (PaletteEntry I G)) :
    ∑ i, entryCount entries i = entries.length := by
  classical
  induction entries with
  | nil => simp [entryCount]
  | cons p rest ih =>
    simp only [entryCount, List.map_cons, List.count_cons, beq_iff_eq, sum_add_distrib, List.length_cons] at ih ⊢
    simp [ih, Nat.add_comm]

theorem palette_entry_displacement (shift : I → G) (entries : List (PaletteEntry I G))
    (hValid : ∀ p ∈ entries, p.row + shift p.type = p.colour) :
    ∑ i, entryCount entries i • shift i =
      (entries.map PaletteEntry.colour).sum - (entries.map PaletteEntry.row).sum := by
  classical
  induction entries with
  | nil => simp [entryCount]
  | cons p rest ih =>
    have hCount (i : I) : entryCount (p :: rest) i = entryCount rest i + (if p.type = i then 1 else 0) := by
      simp [entryCount, List.count_cons]
    simp_rw [hCount, add_nsmul, sum_add_distrib, ih (fun q hq => hValid q (List.mem_cons_of_mem _ hq)),
      List.map_cons, List.sum_cons]
    have hOne : (∑ i : I, (if p.type = i then (1 : ℕ) else 0) • shift i) = shift p.type := by
      simp only [ite_smul, one_nsmul, zero_nsmul, sum_ite_eq, mem_univ, ite_true]
    rw [hOne, ← hValid p (List.mem_cons_self ..)]
    abel

theorem rounded_palette_discrepancy {V : Type*} [Fintype V] (type : V → I)
    (shift : I → G) (entries : List (PaletteEntry I G)) (D : I → ℕ)
    (hValid : ∀ p ∈ entries, p.row + shift p.type = p.colour)
    (hSize : entries.length = Fintype.card V)
    (hBalance : (entries.map PaletteEntry.colour).sum - (entries.map PaletteEntry.row).sum =
      ∑ i, Nat.card {v // type v = i} • shift i)
    (hError : ∀ i, |(Nat.card {v // type v = i} : ℤ) - entryCount entries i| ≤ (D i : ℤ)) :
    let delta (i : I) := (Nat.card {v // type v = i} : ℤ) - entryCount entries i
    (∑ i, delta i) = 0 ∧ (∑ i, delta i • shift i) = 0 ∧ ∀ i, |delta i| ≤ (D i : ℤ) := by
  classical
  intro delta
  have hMass : (∑ i, Nat.card {v // type v = i}) = Fintype.card V := by
    simp_rw [Nat.card_eq_fintype_card]
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv type)
  refine ⟨?_, ?_, hError⟩
  · have hMassZ : ∑ i, (Nat.card {v // type v = i} : ℤ) = Fintype.card V := by exact_mod_cast hMass
    have hSizeZ : ∑ i, (entryCount entries i : ℤ) = Fintype.card V := by
      exact_mod_cast (sum_palette_entry_counts entries).trans hSize
    simp only [delta, sum_sub_distrib, hMassZ, hSizeZ, sub_self]
  · have hd (i : I) : delta i • shift i =
        Nat.card {v // type v = i} • shift i - entryCount entries i • shift i := by
      rw [show delta i = (Nat.card {v // type v = i} : ℤ) - entryCount entries i from rfl,
        sub_zsmul, natCast_zsmul, natCast_zsmul, sub_eq_add_neg]
    simp only [hd, sum_sub_distrib, palette_entry_displacement shift entries hValid, hBalance, sub_self]

omit [Fintype I] in
theorem exists_palette_matching_entries {V : Type*} [Fintype V] (shift : I → G)
    (row colour : V → G) (type : V → I)
    (hRow : Function.Injective row) (hColour : Function.Injective colour)
    (hValid : ∀ v, row v + shift (type v) = colour v) :
    ∃ entries : List (PaletteEntry I G), entries.length = Fintype.card V ∧
      (entries.map PaletteEntry.row).Nodup ∧ (entries.map PaletteEntry.colour).Nodup ∧
      (∀ x, x ∈ entries.map PaletteEntry.row ↔ x ∈ Set.range row) ∧
      (∀ y, y ∈ entries.map PaletteEntry.colour ↔ y ∈ Set.range colour) ∧
      (∀ i, entryCount entries i = Nat.card {v // type v = i}) ∧
      ∀ p ∈ entries, p.row + shift p.type = p.colour := by
  classical
  let e := Fintype.equivFin V
  let make (j : Fin (Fintype.card V)) : PaletteEntry I G := ⟨type (e.symm j), row (e.symm j), colour (e.symm j)⟩
  let entries := List.ofFn make
  have hLen : entries.length = Fintype.card V := List.length_ofFn
  have hMap (f : PaletteEntry I G → G) : entries.map f = List.ofFn (fun j => f (make j)) := by
    simp only [entries, List.map_ofFn, Function.comp_def]
  have hSites (f : V → G) (proj : PaletteEntry I G → G) (hf : ∀ j, proj (make j) = f (e.symm j)) (hInj : Function.Injective f) :
      (entries.map proj).Nodup ∧ ∀ x, x ∈ entries.map proj ↔ x ∈ Set.range f := by
    rw [hMap]
    simp only [hf]
    refine ⟨List.nodup_ofFn_ofInjective (hInj.comp e.symm.injective), fun x => ?_⟩
    rw [List.mem_ofFn, Set.mem_range]
    exact ⟨fun ⟨j, hj⟩ => ⟨e.symm j, hj⟩, fun ⟨v, hv⟩ => ⟨e v, by simpa only [e.symm_apply_apply] using hv⟩⟩
  obtain ⟨hR, hRows⟩ := hSites row PaletteEntry.row (fun _ => rfl) hRow
  obtain ⟨hC, hCols⟩ := hSites colour PaletteEntry.colour (fun _ => rfl) hColour
  refine ⟨entries, hLen, hR, hC, hRows, hCols, fun i => ?_, ?_⟩
  · rw [← matching_entry_count_eq entries]
    let index : Fin entries.length ≃ V := (finCongr hLen).trans e.symm
    have he (j : Fin entries.length) : (entries.get j).type = type (index j) :=
      congrArg PaletteEntry.type (List.get_ofFn make j)
    exact Nat.card_congr (index.subtypeEquiv (fun j => by rw [he]))
  · intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    exact hValid (e.symm j)

end HarmoniousTrees.Compact
