module

public import HarmoniousTrees.Compact.RankGroups

@[expose] public section

/-! The finite partition of ranks supplies group ranks, signs, and the
nonadjacency property for the ranked forest labelling. -/

namespace HarmoniousTrees.Compact

variable {Index : Type*} [Fintype Index] {classes : Index → Finset ℕ} {exceptions : Finset ℕ} {L : ℕ}

namespace GroupedRankPairs

variable (P : GroupedRankPairs classes exceptions L)

abbrev Rank (L : ℕ) := (Finset.Icc 1 L : Finset ℕ)

noncomputable def owner (r : Rank L) : P.pairs :=
  let witness := (P.cover r.val r.property).exists.choose
  ⟨witness, (P.cover r.val r.property).exists.choose_spec.1⟩

theorem owner_contains (r : Rank L) : (P.owner r).val.1 = r.val ∨ (P.owner r).val.2 = r.val :=
  (P.cover r.val r.property).exists.choose_spec.2

theorem owner_eq_iff (r : Rank L) (pair : P.pairs) : P.owner r = pair ↔ pair.val.1 = r.val ∨ pair.val.2 = r.val := by
  constructor
  · intro h
    rw [← h]
    exact P.owner_contains r
  · intro h
    apply Subtype.ext
    exact (ExistsUnique.unique (P.cover r.val r.property)
      ⟨(P.owner r).property, P.owner_contains r⟩ ⟨pair.property, h⟩)

theorem first_rank_mem (pair : P.pairs) : pair.val.1 ∈ (Finset.Icc 1 L : Finset ℕ) := by
  have h := P.rankBounds pair.val pair.property
  exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩

theorem pair_rank_injective : Function.Injective (fun p : P.pairs => p.val.1) := by
  intro p q he
  let r : Rank L := ⟨p.val.1, P.first_rank_mem p⟩
  have hp : P.owner r = p := (P.owner_eq_iff r p).mpr (Or.inl rfl)
  have hq : P.owner r = q := (P.owner_eq_iff r q).mpr (Or.inl he.symm)
  exact hp.symm.trans hq

noncomputable def sign (r : Rank L) : ℤ :=
  if r.val = (P.owner r).val.1 then 1 else -1

theorem sign_unit (r : Rank L) : P.sign r = 1 ∨ P.sign r = -1 := by
  unfold sign
  split_ifs <;> simp

theorem sign_first (r : Rank L) (p : P.pairs) (h : p.val.1 = r.val) : P.sign r = 1 := by
  have hOwner := (P.owner_eq_iff r p).mpr (Or.inl h)
  simp [sign, hOwner, h]

theorem sign_second (r : Rank L) (p : P.pairs) (h : p.val.2 = r.val) : P.sign r = -1 := by
  have hOwner := (P.owner_eq_iff r p).mpr (Or.inr h)
  have hn : r.val ≠ p.val.1 := h ▸ (P.rankBounds p.val p.property).2.1.ne.symm
  simp [sign, hOwner, hn]

theorem sign_injective_within_owner {r s : Rank L} (hOwner : P.owner r = P.owner s)
    (hSign : P.sign r = P.sign s) : r = s := by
  have hr := P.owner_contains r
  have hs := P.owner_contains s
  rw [← hOwner] at hs
  unfold sign at hSign
  rw [← hOwner] at hSign
  apply Subtype.ext
  by_cases h1 : r.val = (P.owner r).val.1 <;> by_cases h2 : s.val = (P.owner r).val.1
  · exact h1.trans h2.symm
  · simp [h1, h2] at hSign
  · simp [h1, h2] at hSign
  · have hr' := hr.resolve_left (fun h => h1 h.symm)
    have hs' := hs.resolve_left (fun h => h2 h.symm)
    exact hr'.symm.trans hs'

/-- A real pair comes from an independent class. A singleton has only
one actual rank, so it cannot split an edge across its positions. -/
theorem owner_ne_of_adj {adj : ℕ → ℕ → Prop} (hLoop : ∀ r, ¬adj r r)
    (hIndependent : ∀ i, ∀ r ∈ classes i, ∀ s ∈ classes i, ¬adj r s)
    {r s : Rank L} (hAdj : adj r.val s.val) : P.owner r ≠ P.owner s := by
  intro he
  let pair := P.owner r
  have hr : pair.val.1 = r.val ∨ pair.val.2 = r.val := (P.owner_eq_iff r pair).mp rfl
  have hs : pair.val.1 = s.val ∨ pair.val.2 = s.val := (P.owner_eq_iff s pair).mp he.symm
  rcases (P.source pair.val).mp pair.property with ⟨i, hi⟩ | ⟨_, hTail⟩
  · have hFirst := (P.classPairs i).first_mem pair.val hi
    have hSecond := (P.classPairs i).second_mem pair.val hi
    have hBelongs (t : Rank L) (h : pair.val.1 = t.val ∨ pair.val.2 = t.val) : t.val ∈ classes i := by
      rcases h with h | h
      · exact h ▸ hFirst
      · have hMax := (Finset.mem_Icc.mp t.property).2
        have hn : pair.val.2 ≠ L + 1 := by omega
        exact h ▸ hSecond.resolve_right hn
    exact hIndependent i r.val (hBelongs r hr) s.val (hBelongs s hs) hAdj
  · have hR := (Finset.mem_Icc.mp r.property).2
    have hS := (Finset.mem_Icc.mp s.property).2
    have hr' := hr.resolve_right (by omega)
    have hs' := hs.resolve_right (by omega)
    rw [← hr', ← hs'] at hAdj
    exact hLoop _ hAdj

end GroupedRankPairs

end HarmoniousTrees.Compact
