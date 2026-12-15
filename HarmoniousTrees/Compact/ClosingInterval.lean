module

public import HarmoniousTrees.Compact.Interval

@[expose] public section

/-! Reserve exact integer offsets at the second input of a closing triple. -/

namespace HarmoniousTrees.Compact

def reservedOffsets (L : ℕ) : List ℤ :=
  (List.range L).map (fun i => -((i+1 : ℕ) : ℤ))

theorem reservedOffsets_nodup (L : ℕ) : (reservedOffsets L).Nodup :=
  List.nodup_range.map (by
    intro a b h
    have : -((a+1 : ℕ) : ℤ) = -((b+1 : ℕ) : ℤ) := h
    omega)

theorem mem_reservedOffsets {L : ℕ} {v : ℤ} :
    v ∈ reservedOffsets L ↔ -(L : ℤ) ≤ v ∧ v < 0 := by
  rw [reservedOffsets,List.mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have := List.mem_range.mp hi
    omega
  · intro h
    let i := (-v-1).toNat
    have hi : (i : ℤ) = -v-1 := Int.toNat_of_nonneg (by omega)
    exact ⟨i,List.mem_range.mpr (by omega),by push_cast; omega⟩

theorem interval_rows_inside_offsets {A B s d : ℤ} (P : IntervalPath A B s d) {L : ℕ}
    (hL : P.width ≤ (L : ℤ)) {r : ℤ} (hr : r ∈ P.arrows.map Prod.fst) :
    r-s ∈ reservedOffsets L := by
  rw [P.rows] at hr
  have hInside := P.inside r ((List.dropLast_sublist _).subset hr)
  have hLast : P.vertices.dropLast ++ [s] = P.vertices :=
    List.dropLast_append_getLast? _ P.last
  have hNo : s ∉ P.vertices.dropLast := by
    have h := List.nodup_append.mp (hLast ▸ P.nodup)
    exact fun hs => h.2.2 _ hs _ (by simp) rfl
  have hNe : r ≠ s := fun h => hNo (h ▸ hr)
  apply mem_reservedOffsets.mpr
  change s-P.width ≤ r ∧ r ≤ s at hInside
  omega

end HarmoniousTrees.Compact
