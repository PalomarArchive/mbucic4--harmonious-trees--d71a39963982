module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Place the unused opposite leaf pairs in a common interval, avoiding all
earlier labels without paying the sum of their shift magnitudes. -/

namespace HarmoniousTrees.Compact

private theorem fresh_pair_base (used slots : Finset ℤ) (shift : ℤ) (hRoom : 2 * used.card < slots.card) :
    ∃ t ∈ slots, t ∉ used ∧ t + shift ∉ used := by
  let blocked := used ∪ used.image (· - shift)
  have hBound : blocked.card ≤ 2 * used.card := by
    have h := (Finset.card_union_le used (used.image (· - shift))).trans
      (Nat.add_le_add_left Finset.card_image_le used.card)
    change (used ∪ used.image (· - shift)).card ≤ _
    omega
  have hSome : ∃ t ∈ slots, t ∉ blocked := by
    by_contra! no
    have h := Finset.card_le_card (show slots ⊆ blocked from fun t ht => no t ht)
    omega
  obtain ⟨t, ht, hn⟩ := hSome
  exact ⟨t, ht, fun h => hn (Finset.mem_union_left _ h), fun h => hn (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨t + shift, h, by omega⟩))⟩

/-- Give every remaining pair with shifts `a,-a` the two labels `t,t+a`.
Freshness requires only enough base choices to avoid the occupied sites. -/
theorem place_opposite_pair_cycles (shifts : List ℤ) (used : Finset ℤ) (origin maxShift : ℤ)
    (slots : ℕ) (hShift : ∀ a ∈ shifts, 0 < a ∧ a ≤ maxShift)
    (hRoom : 2 * (used.card + 2 * shifts.length) < slots + 1) :
    ∃ arrows : List (ℤ × ℤ),
      arrows.map (fun a => a.2 - a.1) = (shifts.map (fun a => [a, -a])).flatten ∧
      (arrows.map Prod.fst).Nodup ∧ (arrows.map Prod.snd).Nodup ∧
      (arrows.map Prod.fst).Perm (arrows.map Prod.snd) ∧
      ∀ a ∈ arrows, a.1 ∉ used ∧ a.2 ∉ used ∧
        a.1 ∈ Set.Icc origin (origin + slots + maxShift) ∧ a.2 ∈ Set.Icc origin (origin + slots + maxShift) := by
  induction shifts generalizing used with
  | nil => exact ⟨[], rfl, .nil, .nil, .nil, fun _ h => (List.not_mem_nil h).elim⟩
  | cons s shifts ih =>
    let interval := Finset.Icc origin (origin + slots)
    have hInterval : interval.card = slots + 1 := by
      unfold interval
      rw [Int.card_Icc]
      omega
    have hRoom' : 2 * used.card < interval.card := by
      rw [hInterval]
      omega
    obtain ⟨t, ht, h1, h2⟩ := fresh_pair_base used interval s hRoom'
    obtain ⟨hS, hMax⟩ := hShift s List.mem_cons_self
    let used' := insert t (insert (t + s) used)
    have hDifferent : t ≠ t + s := by omega
    have hNew : t ∉ insert (t + s) used := by simp [hDifferent, h1]
    have hSize : used'.card = used.card + 2 := by
      simp [used', Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem hNew, Nat.add_assoc]
    have hRoomNext : 2 * (used'.card + 2 * shifts.length) < slots + 1 := by
      rw [hSize]
      simp only [List.length_cons] at hRoom
      omega
    obtain ⟨arrows, hShifts, hRows, hCols, hPerm, hAvoid⟩ := ih used'
      (fun a ha => hShift a (List.mem_cons_of_mem _ ha)) hRoomNext
    have hT : t ∈ Set.Icc origin (origin + slots + maxShift) := by
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp ht
      exact ⟨hl, by omega⟩
    have hTS : t + s ∈ Set.Icc origin (origin + slots + maxShift) := by
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp ht
      exact ⟨by omega, by omega⟩
    have hOld : used ⊆ used' := fun u hu => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)
    have hNewSite {pick : ℤ × ℤ → ℤ} (hPick : ∀ a, pick a = a.1 ∨ pick a = a.2) (x : ℤ)
        (hx : x ∈ used') : x ∉ arrows.map pick := by
      intro he
      obtain ⟨a, ha, he⟩ := List.mem_map.mp he
      obtain ⟨hn1, hn2, _, _⟩ := hAvoid a ha
      rcases hPick a with h | h
      · exact hn1 ((h.symm.trans he) ▸ hx)
      · exact hn2 ((h.symm.trans he) ▸ hx)
    have hRowT := hNewSite (pick := Prod.fst) (fun _ => Or.inl rfl) t (Finset.mem_insert_self _ _)
    have hRowTS := hNewSite (pick := Prod.fst) (fun _ => Or.inl rfl) (t + s)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hColT := hNewSite (pick := Prod.snd) (fun _ => Or.inr rfl) t (Finset.mem_insert_self _ _)
    have hColTS := hNewSite (pick := Prod.snd) (fun _ => Or.inr rfl) (t + s)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    refine ⟨(t, t + s) :: (t + s, t) :: arrows, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hShifts]
    · exact List.nodup_cons.mpr ⟨by simp [hDifferent, hRowT], List.nodup_cons.mpr ⟨hRowTS, hRows⟩⟩
    · exact List.nodup_cons.mpr ⟨by simp [hDifferent.symm, hColTS], List.nodup_cons.mpr ⟨hColT, hCols⟩⟩
    · exact (List.Perm.swap (t + s) t _).trans (hPerm.cons t |>.cons (t + s))
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨h1, h2, hT, hTS⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨h2, h1, hTS, hT⟩
      obtain ⟨h1', h2', hr, hc⟩ := hAvoid a ha
      exact ⟨fun h => h1' (hOld h), fun h => h2' (hOld h), hr, hc⟩

end HarmoniousTrees.Compact
