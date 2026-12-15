module

public import HarmoniousTrees.Compact.OrdinaryClosing
public import HarmoniousTrees.Compact.OrdinaryCycles

@[expose] public section

/-! Complete a closing triple for any sequence of exposed-parent shifts,
including repetitions and the case of an empty exposed list. -/

namespace HarmoniousTrees.Compact

open RootedChains

theorem exists_complete_integral_closing (g : Fin 3 → ClosingGroup) (ordinary : List ℤ)
    (negative : Fin 3 → List ℤ) (S : Finset ℤ) {aHub bHub C : ℤ}
    (hC : 0 ≤ C) (hShift : ∀ d ∈ ordinary, |d| ≤ C)
    (hNegative : ∀ i, (negative i).Nodup) (hHub : 0 ≤ aHub*bHub)
    (hInterval : ∀ s d : ℤ, 0 ≤ d → Nonempty (IntervalPath aHub bHub s d)) :
    ∃ (path : List ℤ) (cycles : List (ℤ × ℤ)),
      (path ++ stepShifts cycles).Perm ordinary ∧
      (labels Int.add 0 path).Nodup ∧
      output Int.add 0 path = output Int.add 0 ordinary ∧
      (cycles.map Prod.fst).Nodup ∧ (cycles.map Prod.snd).Perm (cycles.map Prod.fst) ∧
      (∀ x ∈ cycles.map Prod.fst, x ∉ S ∧
        |x| ≤ (((ordinary.length*(S.card+ordinary.length)+1 : ℕ) : ℤ))+(ordinary.length : ℤ)*C) ∧
      Nonempty (IntegralClosing g path negative (S ∪ (cycles.map Prod.fst).toFinset) aHub bHub) := by
  obtain ⟨path,parts,hAll,hEnd,hPath,hParts⟩ := exists_simple_shift_chains ordinary
  have hSteps (ds : List ℤ) (hds : ds ∈ parts) (d : ℤ) (hd : d ∈ ds) : |d| ≤ C := by
    apply hShift d
    exact hAll.mem_iff.mp (List.mem_append_right _ (List.mem_flatten.mpr ⟨ds,hds,hd⟩))
  obtain ⟨cycles,hCycles,hRows,hPerm,hFresh⟩ :=
    exists_ordinary_cycle_arrows parts S hC hSteps (fun _ h => (hParts _ h).2)
  have hLen : parts.flatten.length ≤ ordinary.length := by
    have h := hAll.length_eq
    rw [List.length_append] at h
    omega
  refine ⟨path,cycles,hCycles.symm ▸ hAll,(List.nodup_append.mp hPath).1,hEnd,hRows,hPerm,?_,
    exists_integral_closing g path negative _ (by rw [hEnd]; exact hPath) hNegative hHub hInterval⟩
  intro x hx
  exact ⟨(hFresh x hx).1,(hFresh x hx).2.trans (by gcongr)⟩

end HarmoniousTrees.Compact
