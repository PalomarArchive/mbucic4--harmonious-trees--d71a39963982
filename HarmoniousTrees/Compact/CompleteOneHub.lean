module

public import HarmoniousTrees.Compact.CompleteClosing
public import HarmoniousTrees.Compact.ClosingDenominator

@[expose] public section

/-! Close an arbitrary exposed list without drawing any hub leaves after
the common denominator of a one-hub layer has been cleared. -/

namespace HarmoniousTrees.Compact

open RootedChains

theorem exists_complete_one_hub_closing (g : Fin 3 → ClosingGroup) (ordinary : List ℤ)
    (negative : Fin 3 → List ℤ) (S : Finset ℤ) {C : ℤ}
    (hC : 0 ≤ C) (hShift : ∀ d ∈ ordinary, |d| ≤ C)
    (hNegative : ∀ i, (negative i).Nodup) (D : ℕ)
    (hDenominator : ∀ i, (g i).terminal.coeff.2 ≤ D)
    (hOffsets : ∀ i r, r ∈ (g i).seeds → (D.factorial : ℤ) ∣ r.offset)
    (hDiv : ∀ d ∈ ordinary, (D.factorial : ℤ) ∣ d) :
    ∃ (path : List ℤ) (cycles : List (ℤ × ℤ)),
      (path ++ stepShifts cycles).Perm ordinary ∧
      (labels Int.add 0 path).Nodup ∧
      output Int.add 0 path = output Int.add 0 ordinary ∧
      (cycles.map Prod.fst).Nodup ∧ (cycles.map Prod.snd).Perm (cycles.map Prod.fst) ∧
      (∀ x ∈ cycles.map Prod.fst, x ∉ S ∧
        |x| ≤ (((ordinary.length*(S.card+ordinary.length)+1 : ℕ) : ℤ))+(ordinary.length : ℤ)*C) ∧
      ∃ Q : IntegralClosing g path negative (S ∪ (cycles.map Prod.fst).toFinset) 0 1,
        Q.deficit = 0 ∧ Q.interval.arrows = [] := by
  obtain ⟨path,parts,hAll,hEnd,hPath,hParts⟩ := exists_simple_shift_chains ordinary
  have hIn (a : ℤ) (ha : a ∈ path) : a ∈ ordinary :=
    hAll.mem_iff.mp (List.mem_append_left _ ha)
  have hSteps (ds : List ℤ) (hds : ds ∈ parts) (d : ℤ) (hd : d ∈ ds) : |d| ≤ C :=
    hShift d (hAll.mem_iff.mp (List.mem_append_right _ (List.mem_flatten.mpr ⟨ds,hds,hd⟩)))
  obtain ⟨cycles,hCycles,hRows,hPerm,hFresh⟩ :=
    exists_ordinary_cycle_arrows parts S hC hSteps (fun _ h => (hParts _ h).2)
  have hLen : parts.flatten.length ≤ ordinary.length := by
    have h := hAll.length_eq
    rw [List.length_append] at h
    omega
  have hFullPath : (labels Int.add 0 path ++ [output Int.add 0 path]).Nodup := by
    rwa [hEnd]
  refine ⟨path,cycles,hCycles.symm ▸ hAll,(List.nodup_append.mp hFullPath).1,hEnd,hRows,hPerm,?_,
    exists_closing_without_hub_use g path negative _ D hFullPath hNegative hDenominator hOffsets
      (fun a ha => hDiv a (hIn a ha))⟩
  intro x hx
  exact ⟨(hFresh x hx).1,(hFresh x hx).2.trans (by gcongr)⟩

end HarmoniousTrees.Compact
