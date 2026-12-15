module

public import HarmoniousTrees.Compact.ConsecutivePairs
public import HarmoniousTrees.Compact.CoreForms

@[expose] public section

/-! Give both vertices in every opposite pair their exact batch, offset and
sign. This includes the unused pairs assigned to empty batches. -/

namespace HarmoniousTrees.Compact

namespace ConsecutivePairs

variable {ranks : Finset ℕ} {last : ℕ} (plan : ConsecutivePairs ranks last)

noncomputable def pairPositionEquiv (hEven : ranks.card % 2 = 0) : plan.pairs × Bool ≃ ranks := by
  let select (a : plan.pairs × Bool) : ranks :=
    if a.2 then ⟨a.1.val.2, plan.no_tail_when_even hEven _ a.1.property⟩
    else ⟨a.1.val.1, plan.first_mem _ a.1.property⟩
  have hSelect (a : plan.pairs × Bool) : a.1.val.1 = (select a).val ∨ a.1.val.2 = (select a).val := by
    rcases a with ⟨p, side⟩
    cases side <;> simp [select]
  have hPairInjective : Function.Injective select := by
    rintro ⟨p, s⟩ ⟨q, t⟩ he
    have hp := hSelect (p, s)
    have hq := hSelect (q, t)
    rw [← he] at hq
    have hOwn := (plan.cover (select (p, s)).val (select (p, s)).property).unique
      ⟨p.property, hp⟩ ⟨q.property, hq⟩
    have hSame : p = q := Subtype.ext hOwn
    subst q
    have hStrict := plan.ascending p.val p.property
    cases s <;> cases t <;> simp [select] at he ⊢ <;> omega
  have hPairSurjective : Function.Surjective select := by
    intro r
    obtain ⟨p, ⟨hp, hr⟩, -⟩ := plan.cover r.val r.property
    rcases hr with hl | hh
    · exact ⟨(⟨p, hp⟩, false), Subtype.ext hl⟩
    · exact ⟨(⟨p, hp⟩, true), Subtype.ext hh⟩
  exact Equiv.ofBijective select ⟨hPairInjective, hPairSurjective⟩

@[simp] theorem pairPositionEquiv_first (hEven : ranks.card % 2 = 0) (p : plan.pairs) :
    (plan.pairPositionEquiv hEven (p, false)).val = p.val.1 := rfl

@[simp] theorem pairPositionEquiv_second (hEven : ranks.card % 2 = 0) (p : plan.pairs) :
    (plan.pairPositionEquiv hEven (p, true)).val = p.val.2 := rfl

end ConsecutivePairs

noncomputable def providerVertexSlots {V Batch : Type*} {providers : Finset V} {ranks : Finset ℕ} {last : ℕ}
    (rank : providers ≃ ranks) (plan : ConsecutivePairs ranks last) (hEven : ranks.card % 2 = 0)
    (slots : (Batch × Bool) ≃ plan.pairs) : providers ≃ (Batch × Bool) × Bool :=
  rank.trans ((plan.pairPositionEquiv hEven).symm.trans (slots.symm.prodCongr (Equiv.refl Bool)))

theorem providerForm_eval {Batch : Type*} [Fintype Batch] [DecidableEq Batch]
    (digit values : Batch → ℤ) (batch : Batch) (slope neighbour : ℤ) (shifted : Bool) :
    (providerForm digit batch slope shifted neighbour).eval values =
      slope * (values batch - if shifted then digit batch else 0) + neighbour := by
  cases shifted <;> simp [providerForm, singleAxis, AffineForm.eval, ite_mul] <;> ring

theorem provider_magnitude_range {Q digit value : ℤ} (hQ : 0 < Q)
    (hDigit : digit ∈ Set.Icc (-4 * Q) (6 * Q)) (hValue : value ∈ Set.Icc (8 * Q) (9 * Q)) (shifted : Bool) :
    value - (if shifted then digit else 0) ∈ Set.Icc (2 * Q) (13 * Q) := by
  obtain ⟨hdL, hdU⟩ := hDigit
  obtain ⟨hvL, hvU⟩ := hValue
  change _ ≤ value - _ ∧ value - _ ≤ _
  cases shifted <;> simp <;> omega

namespace ProviderTags

variable {V Batch : Type*} [DecidableEq V] [Nonempty Batch] {providers : Finset V}

noncomputable def fromSlots (e : providers ≃ (Batch × Bool) × Bool) : ProviderTags V Batch where
  batch v := if hv : v ∈ providers then (e ⟨v, hv⟩).1.1 else Classical.choice inferInstance
  sign v := if hv : v ∈ providers then if (e ⟨v, hv⟩).2 then -1 else 1 else 1
  shifted v := if hv : v ∈ providers then (e ⟨v, hv⟩).1.2 else false

theorem fromSlots_signature_of_mem (e : providers ≃ (Batch × Bool) × Bool) {v : V} (hv : v ∈ providers) :
    (fromSlots e).signature v = ((e ⟨v, hv⟩).1.1, (if (e ⟨v, hv⟩).2 then -1 else 1), (e ⟨v, hv⟩).1.2) := by
  simp [signature, fromSlots, hv]

theorem fromSlots_label_of_mem [Fintype Batch] [DecidableEq Batch]
    (e : providers ≃ (Batch × Bool) × Bool) {v : V} (hv : v ∈ providers) (old : V → ℤ)
    (digit values : Batch → ℤ) :
    coreLabel providers (fromSlots e) old digit values v =
      (if (e ⟨v, hv⟩).2 then -1 else 1) *
        (values (e ⟨v, hv⟩).1.1 - if (e ⟨v, hv⟩).1.2 then digit (e ⟨v, hv⟩).1.1 else 0) := by
  simp [coreLabel, hv, ProviderTags.site, EarlierSite.form, fromSlots, providerForm_eval]

theorem fromSlots_sign_unit (e : providers ≃ (Batch × Bool) × Bool) {v : V} (hv : v ∈ providers) :
    (fromSlots e).sign v = 1 ∨ (fromSlots e).sign v = -1 := by
  simp only [fromSlots, dite_eq_left hv]
  split <;> simp

theorem fromSlots_signature_injective (e : providers ≃ (Batch × Bool) × Bool) :
    Set.InjOn (fromSlots e).signature (providers : Set V) := by
  intro u hu v hv he
  rw [fromSlots_signature_of_mem e hu, fromSlots_signature_of_mem e hv] at he
  have hBatch := congrArg Prod.fst he
  have hShift := congrArg (fun t : Batch × ℤ × Bool => t.2.2) he
  have hSign := congrArg (fun t : Batch × ℤ × Bool => t.2.1) he
  have hSide : (e ⟨u, hu⟩).2 = (e ⟨v, hv⟩).2 := by
    change (if (e ⟨u, hu⟩).2 then (-1 : ℤ) else 1) = (if (e ⟨v, hv⟩).2 then -1 else 1) at hSign
    cases hU : (e ⟨u, hu⟩).2 <;> cases hV : (e ⟨v, hv⟩).2 <;> simp [hU, hV] at hSign ⊢
  exact congrArg Subtype.val (e.injective (Prod.ext (Prod.ext hBatch hShift) hSide))

theorem fromSlots_at_most_four [DecidableEq Batch] (e : providers ≃ (Batch × Bool) × Bool) (b : Batch) :
    (providers.filter (fun v => (fromSlots e).batch v = b)).card ≤ 4 := by
  classical
  let members := providers.filter (fun v => (fromSlots e).batch v = b)
  let pos (v : members) : (Batch × Bool) × Bool := e ⟨v.val, (Finset.mem_filter.mp v.property).1⟩
  have hBatch (v : members) : (pos v).1.1 = b := by
    have hv := Finset.mem_filter.mp v.property
    simpa [fromSlots, hv.1, pos] using hv.2
  let sides (v : members) : Bool × Bool := ((pos v).1.2, (pos v).2)
  have hInj : Function.Injective sides := by
    intro v w he
    have hShift : (pos v).1.2 = (pos w).1.2 := congrArg (fun z : Bool × Bool => z.1) he
    have hSign : (pos v).2 = (pos w).2 := congrArg (fun z : Bool × Bool => z.2) he
    have hPos : pos v = pos w := Prod.ext (Prod.ext ((hBatch v).trans (hBatch w).symm) hShift) hSign
    exact Subtype.ext (congrArg (fun z : providers => z.val) (e.injective hPos))
  have h := Fintype.card_le_of_injective sides hInj
  simpa [members, Fintype.card_prod, Fintype.card_coe] using h

end ProviderTags

end HarmoniousTrees.Compact
