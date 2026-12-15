module

public import HarmoniousTrees.Compact.ProviderAllocation

@[expose] public section

/-! Each used digit batch receives exactly its two allocated pairs. The
remaining pairs fill empty batches without changing the active allocation. -/

namespace HarmoniousTrees.Compact

variable {R V P : Type*} [DecidableEq R] [DecidableEq V] [DecidableEq P]
variable {requests : Finset R} {shift : R → ℕ} {B Q M : ℕ}
variable {providers : Finset P} {starts : R → Finset V} {exclude : V → Finset P}

namespace ProviderAllocation

variable (allocation : ProviderAllocation requests shift B Q M providers starts exclude)

abbrev Batch (m : ℕ) := allocation.plan.batches ⊕ Fin (m - allocation.plan.batches.card)

def batchDigit {m : ℕ} : allocation.Batch m → ℤ
  | .inl b => b.val.1
  | .inr _ => 4 * (Q : ℤ)

structure CompleteSlots (m : ℕ) where
  pairAt : (allocation.Batch m × Bool) ≃ providers
  assigned : ∀ (batch : allocation.plan.batches) side,
    (pairAt (.inl batch, side)).val ∈ allocation.pairs batch.val

noncomputable def batchFor {m : ℕ} (r : requests) (side : Bool) : allocation.Batch m :=
  let h : (r.val, side) ∈ occurrences requests := Finset.mem_product.mpr ⟨r.property, Finset.mem_univ _⟩
  let witness := (allocation.plan.unique (r.val, side) h).exists
  .inl ⟨witness.choose, witness.choose_spec.1⟩

theorem batchFor_eq_digit {m : ℕ} (r : requests) (side : Bool) :
    allocation.batchDigit (allocation.batchFor (m := m) r side) = digitOccurrence Q M shift (r.val, side) := by
  let h : (r.val, side) ∈ occurrences requests := Finset.mem_product.mpr ⟨r.property, Finset.mem_univ _⟩
  let witness := (allocation.plan.unique (r.val, side) h).exists
  exact (allocation.plan.labelled witness.choose witness.choose_spec.1 _ witness.choose_spec.2).2.symm

theorem batchFor_eq_iff {m : ℕ} (r : requests) (side : Bool) (batch : allocation.plan.batches) :
    allocation.batchFor (m := m) r side = Sum.inl batch ↔ (r.val, side) ∈ batch.val.2 := by
  let h : (r.val, side) ∈ occurrences requests := Finset.mem_product.mpr ⟨r.property, Finset.mem_univ _⟩
  let witness := (allocation.plan.unique (r.val, side) h).exists
  let chosen : allocation.plan.batches := ⟨witness.choose, witness.choose_spec.1⟩
  change Sum.inl chosen = Sum.inl batch ↔ (r.val, side) ∈ batch.val.2
  constructor
  · intro he
    rw [← Sum.inl.inj he]
    exact witness.choose_spec.2
  · intro hb
    have he := (allocation.plan.unique (r.val, side) h).unique
      ⟨chosen.property, witness.choose_spec.2⟩ ⟨batch.property, hb⟩
    exact congrArg Sum.inl (Subtype.ext he)

theorem batchFor_load {m : ℕ} (batch : allocation.Batch m) (hB : 100 ≤ B) :
    ((Finset.univ : Finset (requests × Bool)).filter
      (fun p => allocation.batchFor p.1 p.2 = batch)).card + 2 ≤ B := by
  classical
  cases batch with
  | inl b =>
    change ((Finset.univ : Finset (requests × Bool)).filter
      (fun p => allocation.batchFor (m := m) p.1 p.2 = Sum.inl b)).card + 2 ≤ B
    have hCard : ((Finset.univ : Finset (requests × Bool)).filter
        (fun p => allocation.batchFor (m := m) p.1 p.2 = Sum.inl b)).card ≤ b.val.2.card := by
      apply Finset.card_le_card_of_injOn (fun p => (p.1.val, p.2))
      · intro p hp
        exact (allocation.batchFor_eq_iff (m := m) p.1 p.2 b).mp (Finset.mem_filter.mp hp).2
      · intro p hp q hq he
        exact Prod.ext (Subtype.ext (congrArg (fun z : R × Bool => z.1) he)) (congrArg (fun z : R × Bool => z.2) he)
    exact (Nat.add_le_add_right hCard 2).trans (allocation.leaves_enough b.val b.property)
  | inr b =>
    have hNone : ∀ p : requests × Bool, allocation.batchFor p.1 p.2 ≠ (Sum.inr b : allocation.Batch m) := by
      intro p h
      simp [batchFor] at h
    simp [hNone] <;> omega

theorem batchFor_return_load {m : ℕ} (batch : allocation.Batch m) (side : Bool) (hB : 100 ≤ B) :
    ((Finset.univ : Finset (requests × Bool)).filter
      (fun p => allocation.batchFor p.1 side = batch)).card ≤ 2 * B := by
  classical
  let requestsAt := (Finset.univ : Finset requests).filter (fun r => allocation.batchFor r side = batch)
  let occurrencesAt := (Finset.univ : Finset (requests × Bool)).filter (fun p => allocation.batchFor p.1 p.2 = batch)
  have hSub : requestsAt.card ≤ occurrencesAt.card := by
    apply Finset.card_le_card_of_injOn (fun r => (r, side))
    · intro r hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
    · intro r hr s hs h
      exact congrArg Prod.fst h
  have hCap : occurrencesAt.card + 2 ≤ B := allocation.batchFor_load batch hB
  have hSet : (Finset.univ : Finset (requests × Bool)).filter
      (fun p => allocation.batchFor p.1 side = batch) = requestsAt ×ˢ (Finset.univ : Finset Bool) := by
    ext p
    simp [requestsAt]
  rw [hSet, Finset.card_product, Finset.card_univ, Fintype.card_bool]
  omega

theorem CompleteSlots.avoids_start {m : ℕ} (slots : allocation.CompleteSlots m) (r : requests)
    (digitSide pairSide : Bool) {x : V} (hx : x ∈ starts r.val) :
    (slots.pairAt (allocation.batchFor r digitSide, pairSide)).val ∉ exclude x := by
  intro hc
  let h : (r.val, digitSide) ∈ occurrences requests := Finset.mem_product.mpr ⟨r.property, Finset.mem_univ _⟩
  let witness := (allocation.plan.unique _ h).exists
  let batch : allocation.plan.batches := ⟨witness.choose, witness.choose_spec.1⟩
  have hPair := slots.assigned batch pairSide
  have hAllowed := (allocation.pairSpec batch.val batch.property).1 hPair
  have hBlocked : (slots.pairAt (.inl batch, pairSide)).val ∈ batchBlockedPairs starts exclude batch.val :=
    Finset.mem_biUnion.mpr ⟨(r.val, digitSide), witness.choose_spec.2, Finset.mem_biUnion.mpr ⟨x, hx, hc⟩⟩
  exact (Finset.mem_sdiff.mp hAllowed).2 hBlocked

theorem CompleteSlots.batch_ne_of_excluded {m : ℕ} (slots : allocation.CompleteSlots m)
    (r : requests) (side : Bool) {x : V} (hx : x ∈ starts r.val) (p : providers)
    (hp : p.val ∈ exclude x) : (slots.pairAt.symm p).1 ≠ allocation.batchFor r side := by
  intro he
  have h := CompleteSlots.avoids_start allocation slots r side (slots.pairAt.symm p).2 hx
  have hPair : (allocation.batchFor r side, (slots.pairAt.symm p).2) = slots.pairAt.symm p :=
    Prod.ext he.symm rfl
  rw [hPair, Equiv.apply_symm_apply] at h
  exact h hp

theorem exists_complete_slots {m : ℕ} (hm : 0 < m) (hCount : providers.card = 2 * m) :
    Nonempty (allocation.CompleteSlots m) := by
  classical
  let pick (batch : allocation.plan.batches) : Bool ≃ allocation.pairs batch.val :=
    Fintype.equivOfCardEq (by simp [Fintype.card_coe, (allocation.pairSpec batch.val batch.property).2])
  let used : allocation.plan.batches × Bool → providers := fun (batch, side) =>
    ⟨(pick batch side).val, (Finset.mem_sdiff.mp ((allocation.pairSpec batch.val batch.property).1
      (pick batch side).property)).1⟩
  have hUsed : Function.Injective used := by
    rintro ⟨b, s⟩ ⟨c, t⟩ h
    have hEq : (pick b s).val = (pick c t).val := congrArg Subtype.val h
    by_cases hbc : b = c
    · subst c
      have hst := (pick b).injective (Subtype.ext hEq)
      rw [hst]
    · have hDisj := allocation.disjoint b.property c.property (fun h => hbc (Subtype.ext h))
      change Disjoint (allocation.pairs b.val) (allocation.pairs c.val) at hDisj
      rw [Finset.disjoint_left] at hDisj
      exact (hDisj (pick b s).property (hEq.symm ▸ (pick c t).property)).elim
  have hLive := Fintype.card_le_of_injective used hUsed
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, hCount] at hLive
  have hCard : Fintype.card (allocation.Batch m × Bool) = providers.card := by
    simp only [Batch, Fintype.card_prod, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin,
      Fintype.card_bool, hCount]
    omega
  have hNonempty : providers.Nonempty := Finset.card_pos.mp (by omega)
  let fallback := hNonempty.choose
  let incl : allocation.plan.batches × Bool → allocation.Batch m × Bool := fun p => (.inl p.1, p.2)
  let f : allocation.Batch m × Bool → P := fun (b, side) => b.elim (fun live => (used (live, side)).val) (fun _ => fallback)
  have hMaps : (Set.range incl).MapsTo f providers := by
    rintro _ ⟨⟨b, s⟩, rfl⟩
    exact (used (b, s)).property
  have hInj : Set.InjOn f (Set.range incl) := by
    rintro _ ⟨⟨b, s⟩, rfl⟩ _ ⟨⟨c, t⟩, rfl⟩ he
    exact congrArg incl (hUsed (Subtype.ext he))
  obtain ⟨equiv, hExtend⟩ := hMaps.exists_equiv_extend_of_card_eq hCard hInj
  refine ⟨⟨equiv, fun b s => ?_⟩⟩
  rw [hExtend (.inl b, s) ⟨(b, s), rfl⟩]
  exact (pick b s).property

theorem batchDigit_bounds {m : ℕ} (hM : 0 < M) (hMQ : M ≤ Q)
    (hShift : ∀ r ∈ requests, shift r ≤ 2 * Q) (batch : allocation.Batch m) :
    3 * (Q : ℤ) ≤ |allocation.batchDigit batch| ∧ |allocation.batchDigit batch| ≤ 6 * (Q : ℤ) := by
  have hQ : 0 < (Q : ℤ) := by omega
  cases batch with
  | inr b =>
    simp only [batchDigit, abs_of_nonneg (show 0 ≤ 4 * (Q : ℤ) from by omega)]
    omega
  | inl b =>
    obtain ⟨⟨r, side⟩, he⟩ := allocation.plan.nonempty b.val b.property
    obtain ⟨hOccurrence, hDigit⟩ := allocation.plan.labelled b.val b.property _ he
    have hRequest := (Finset.mem_product.mp hOccurrence).1
    obtain ⟨hPos, hPosUpper, hNeg, hNegUpper⟩ := digit_bounds hM hMQ (hShift r hRequest)
    change 3 * (Q : ℤ) ≤ |b.val.1| ∧ |b.val.1| ≤ 6 * (Q : ℤ)
    rw [← hDigit]
    cases side
    · simp only [digitOccurrence, Bool.false_eq_true, ite_false]
      rw [abs_of_neg (by omega : negativeDigit Q M (shift r) < 0)]
      omega
    · simp only [digitOccurrence, ite_true]
      rw [abs_of_nonneg (by omega : 0 ≤ positiveDigit Q M (shift r))]
      omega

theorem batchDigit_interval {m : ℕ} (hM : 0 < M) (hMQ : M ≤ Q)
    (hShift : ∀ r ∈ requests, shift r ≤ 2 * Q) (batch : allocation.Batch m) :
    allocation.batchDigit batch ∈ Set.Icc (-4 * (Q : ℤ)) (6 * (Q : ℤ)) := by
  have hQ : 0 < (Q : ℤ) := by omega
  cases batch with
  | inr _ => exact ⟨by change -4 * (Q : ℤ) ≤ 4 * Q; omega,
      by change 4 * (Q : ℤ) ≤ 6 * Q; omega⟩
  | inl b =>
    obtain ⟨⟨r, side⟩, h⟩ := allocation.plan.nonempty b.val b.property
    obtain ⟨hReq, hDigit⟩ := allocation.plan.labelled b.val b.property _ h
    obtain ⟨hPL, hPU, hNL, hNU⟩ := digit_bounds hM hMQ (hShift r (Finset.mem_product.mp hReq).1)
    change b.val.1 ∈ Set.Icc _ _
    rw [← hDigit]
    cases side
    · exact ⟨hNL, by change negativeDigit Q M (shift r) ≤ 6 * (Q : ℤ); omega⟩
    · exact ⟨by change -4 * (Q : ℤ) ≤ positiveDigit Q M (shift r); omega, hPU⟩

end ProviderAllocation

end HarmoniousTrees.Compact
