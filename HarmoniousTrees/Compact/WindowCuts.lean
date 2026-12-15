module

public import HarmoniousTrees.Compact.PathPlaces

@[expose] public section

/-! On one long trunk path, measure distance upwards from its lower
split vertex. Each gap runs from zero or a window's upper endpoint
to the next window's lower endpoint or to the upper split vertex. -/

namespace HarmoniousTrees.Compact

structure WindowCuts (r : ℕ) where
  cuts : Finset (ℕ × ℕ)
  large : 54 ≤ r
  bounds : ∀ s ∈ cuts, 54 ≤ s.1 ∧ s.1 < s.2 ∧ s.2+54 ≤ r
  separated : ∀ s ∈ cuts, ∀ t ∈ cuts, s ≠ t → s.2+54 ≤ t.1 ∨ t.2+54 ≤ s.1

namespace WindowCuts

variable {r : ℕ} (W : WindowCuts r)

def lower := insert 0 (W.cuts.image Prod.snd)
def upper := insert r (W.cuts.image Prod.fst)
def options (l : ℕ) := W.upper.filter (l < ·)

theorem mem_lower {l : ℕ} : l ∈ W.lower ↔ l = 0 ∨ ∃ s ∈ W.cuts, s.2 = l := by
  simp only [lower,Finset.mem_insert,Finset.mem_image]

theorem mem_upper {u : ℕ} : u ∈ W.upper ↔ u = r ∨ ∃ s ∈ W.cuts, s.1 = u := by
  simp only [upper,Finset.mem_insert,Finset.mem_image]

theorem lower_bound {l : ℕ} (h : l ∈ W.lower) : l+54 ≤ r := by
  rcases W.mem_lower.mp h with rfl|⟨s,hs,rfl⟩
  · exact W.large
  · exact (W.bounds s hs).2.2

theorem nonempty (l : W.lower) : (W.options l.val).Nonempty :=
  ⟨r,Finset.mem_filter.mpr ⟨W.mem_upper.mpr (.inl rfl),by have := W.lower_bound l.property; omega⟩⟩

def next (l : W.lower) := (W.options l.val).min' (W.nonempty l)

theorem next_mem (l : W.lower) : W.next l ∈ W.upper ∧ l.val < W.next l :=
  Finset.mem_filter.mp (Finset.min'_mem _ (W.nonempty l))

theorem next_le (l : W.lower) {u} (hu : u ∈ W.upper) (hlt : l.val < u) : W.next l ≤ u :=
  Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hu,hlt⟩)

theorem next_bounds (l : W.lower) : l.val+54 ≤ W.next l ∧ W.next l ≤ r := by
  obtain ⟨hu,hlt⟩ := W.next_mem l
  refine ⟨?_,W.next_le l (W.mem_upper.mpr (.inl rfl)) (by have := W.lower_bound l.property; omega)⟩
  rcases W.mem_upper.mp hu with he|⟨s,hs,he⟩
  · rw [he]; exact W.lower_bound l.property
  have h := W.bounds s hs
  rcases W.mem_lower.mp l.property with hl|⟨t,ht,hl⟩
  · omega
  have h' := W.bounds t ht
  have hn : s ≠ t := by intro e; subst t; omega
  have := W.separated s hs t ht hn
  omega

theorem outside (l : W.lower) {s} (hs : s ∈ W.cuts) :
    s.2 ≤ l.val ∨ W.next l ≤ s.1 := by
  by_cases h : l.val < s.1
  · exact .inr (W.next_le l (W.mem_upper.mpr (.inr ⟨s,hs,rfl⟩)) h)
  have hb := W.bounds s hs
  rcases W.mem_lower.mp l.property with hl|⟨t,ht,hl⟩
  · omega
  by_cases he : s = t
  · subst t; omega
  have ht' := W.bounds t ht
  have := W.separated s hs t ht he
  omega

theorem ordered {l m : W.lower} (h : l.val < m.val) : W.next l < m.val := by
  rcases W.mem_lower.mp m.property with hm|⟨s,hs,hm⟩
  · omega
  have := W.outside l hs
  have := W.bounds s hs
  omega

theorem gap_avoids (l : W.lower) {i} (h : l.val < i) (h' : i < W.next l) :
    ∀ s ∈ W.cuts, i ∉ Finset.Icc s.1 s.2 := by
  intro s hs hi
  have := Finset.mem_Icc.mp hi
  have := W.outside l hs
  omega

theorem covers {i} (hi : i < r) :
    (∃ s ∈ W.cuts, i ∈ Finset.Icc s.1 s.2) ∨ ∃ l : W.lower, l.val ≤ i ∧ i < W.next l := by
  classical
  by_cases h : ∃ s ∈ W.cuts, i ∈ Finset.Icc s.1 s.2
  · exact Or.inl h
  let S := W.lower.filter (· ≤ i)
  have hS : S.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨W.mem_lower.mpr (.inl rfl),Nat.zero_le _⟩⟩
  obtain ⟨hl,hli⟩ := Finset.mem_filter.mp (show S.max' hS ∈ W.lower.filter (· ≤ i) from Finset.max'_mem S hS)
  let l : W.lower := ⟨S.max' hS,hl⟩
  refine Or.inr ⟨l,hli,?_⟩
  by_contra! he
  obtain ⟨hU,hlt⟩ := W.next_mem l
  rcases W.mem_upper.mp hU with hu|⟨s,hs,hu⟩
  · omega
  have hb := W.bounds s hs
  have hSi : s.2 < i := by
    by_contra! hn
    exact h ⟨s,hs,Finset.mem_Icc.mpr ⟨by omega,hn⟩⟩
  have hsm : s.2 ∈ S := Finset.mem_filter.mpr ⟨W.mem_lower.mpr (.inr ⟨s,hs,rfl⟩),hSi.le⟩
  have hMax : s.2 ≤ l.val := Finset.le_max' _ _ hsm
  omega

end WindowCuts
end HarmoniousTrees.Compact
