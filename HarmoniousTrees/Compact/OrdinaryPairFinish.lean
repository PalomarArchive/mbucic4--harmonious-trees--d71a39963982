module

public import HarmoniousTrees.Compact.PairCycles
public import HarmoniousTrees.Compact.ArrowPatch
public import HarmoniousTrees.Compact.GraphClosingRound

@[expose] public section

/-! Assign all matched heavy leaves on disjoint neutral two-cycles. -/

namespace HarmoniousTrees.Compact.PartialRows

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

theorem install_saved_pairs (P : PartialRows parent root) (keys : List V) (hN : keys.Nodup)
    (hFresh : ∀ v ∈ keys, v ∉ P.used) (hParent : ∀ v ∈ keys, parent v ∈ P.used)
    (shifts : List ℤ) (origin maxShift : ℤ) (slots : ℕ)
    (hShift : ∀ a ∈ shifts, 0 < a ∧ a ≤ maxShift)
    (hGraphShifts : (keys.map (P.value ∘ parent)).Perm (shifts.map (fun a => [a,-a])).flatten)
    (hRoom : 2*((P.rows.map Prod.snd).toFinset.card + 2*shifts.length) < slots+1) :
    ∃ Q : P.Patch, (Q.newRows.map Prod.fst).Perm keys ∧ Q.restore = ∅ ∧ Q.newTemporary = ∅ ∧
      Q.Transfer [] [] ∧
      ∀ t ∈ Q.newRows.map Prod.snd, t ∈ Set.Icc origin (origin+slots+maxShift) := by
  obtain ⟨arrows,hArrows,hRows,_,hPerm,hAvoid⟩ :=
    place_opposite_pair_cycles shifts (P.rows.map Prod.snd).toFinset origin maxShift slots hShift hRoom
  have hValFresh (y : ℤ) (hy : y ∈ arrows.map Prod.fst) : y ∉ P.rows.map Prod.snd := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hy
    exact fun h => (hAvoid e he).1 (List.mem_toFinset.mpr h)
  obtain ⟨Q,hQKeys,hQVals,hRestore,hTemp,hCols⟩ :=
    P.exists_arrow_patch keys hN hFresh hParent arrows (hArrows.symm ▸ hGraphShifts) hRows hValFresh
  have hTransfer : Q.Transfer [] [] := Q.arrow_transfer arrows hRestore hQVals hCols
    (by simpa only [List.nil_append,List.append_nil] using hPerm.symm)
  refine ⟨Q,hQKeys,hRestore,hTemp,hTransfer,?_⟩
  intro t ht
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (hQVals ▸ ht)
  exact (hAvoid e he).2.2.1

end HarmoniousTrees.Compact.PartialRows
