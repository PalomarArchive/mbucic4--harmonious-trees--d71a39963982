module

public import HarmoniousTrees.Compact.ProviderSlots
public import HarmoniousTrees.Compact.DemandLeaves
public import HarmoniousTrees.Compact.ProviderTags
public import HarmoniousTrees.Compact.LeafRoutes

@[expose] public section

/-! Realize all digit occurrences with distinct reserved leaves of their four
providers. Each vertex in a batch contributes one leaf per occurrence. -/

namespace HarmoniousTrees.Compact

namespace ProviderAllocation

variable {R V P W : Type*} [DecidableEq R] [DecidableEq V] [DecidableEq P]
variable {requests : Finset R} {shift : R → ℕ} {B Q M : ℕ}
variable {providerPairs : Finset P} {starts : R → Finset V} {exclude : V → Finset P}
variable (allocation : ProviderAllocation requests shift B Q M providerPairs starts exclude)

abbrev BatchLeafDemand := (requests × Bool) × Bool × Bool

def requestLeafDemands (r : requests) : List (BatchLeafDemand (requests := requests)) :=
  [((r, true), false, false), ((r, true), false, true), ((r, true), true, false), ((r, true), true, true),
    ((r, false), false, false), ((r, false), false, true), ((r, false), true, false), ((r, false), true, true)]

theorem mem_requestLeafDemands (r : requests) (d : BatchLeafDemand (requests := requests)) :
    d ∈ requestLeafDemands r ↔ d.1.1 = r := by
  rcases d with ⟨⟨s, a⟩, b, c⟩
  cases a <;> cases b <;> cases c <;> simp [requestLeafDemands]

theorem all_requestLeafDemands (rs : List requests) (hNo : rs.Nodup) (hAll : ∀ r : requests, r ∈ rs) :
    (rs.flatMap requestLeafDemands).Nodup ∧ ∀ d : BatchLeafDemand (requests := requests), d ∈ rs.flatMap requestLeafDemands := by
  refine ⟨List.nodup_flatMap.mpr ⟨fun r _ => by simp [requestLeafDemands], ?_⟩, ?_⟩
  · exact hNo.imp (fun {a b} h => by
      apply List.disjoint_left.mpr
      intro d ha hb
      exact h (((mem_requestLeafDemands a d).mp ha).symm.trans ((mem_requestLeafDemands b d).mp hb)))
  · intro d
    exact List.mem_flatMap.mpr ⟨d.1.1, hAll _, (mem_requestLeafDemands _ d).mpr rfl⟩

noncomputable def batchLeafParent {m : ℕ} {providers : Finset V}
    (slots : providers ≃ (allocation.Batch m × Bool) × Bool) (demand : BatchLeafDemand (requests := requests)) : providers :=
  slots.symm ((allocation.batchFor demand.1.1 demand.1.2, demand.2.1), demand.2.2)

theorem batchLeafParent_fiber_card {m : ℕ} {providers : Finset V}
    (slots : providers ≃ (allocation.Batch m × Bool) × Bool) (v : providers) :
    Nat.card {d : BatchLeafDemand (requests := requests) // allocation.batchLeafParent slots d = v} =
      ((Finset.univ : Finset (requests × Bool)).filter
        (fun p => allocation.batchFor p.1 p.2 = (slots v).1.1)).card := by
  classical
  let batch := (slots v).1.1
  let uses := (Finset.univ : Finset (requests × Bool)).filter
    (fun p => allocation.batchFor p.1 p.2 = batch)
  let map (d : {d : BatchLeafDemand (requests := requests) // allocation.batchLeafParent slots d = v}) : uses := by
    have h := congrArg slots d.property
    rw [batchLeafParent, Equiv.apply_symm_apply] at h
    have hBatch := congrArg (fun p : (allocation.Batch m × Bool) × Bool => p.1.1) h
    exact ⟨d.val.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBatch⟩⟩
  have hMap : Function.Injective map := by
    intro d e he
    have hOccurrence : d.val.1 = e.val.1 := congrArg (fun z : uses => z.val) he
    have hParent : allocation.batchLeafParent slots d.val = allocation.batchLeafParent slots e.val :=
      d.property.trans e.property.symm
    have hSlot := slots.symm.injective hParent
    have hShifted : d.val.2.1 = e.val.2.1 := congrArg (fun p : (allocation.Batch m × Bool) × Bool => p.1.2) hSlot
    have hSign : d.val.2.2 = e.val.2.2 := congrArg (fun p : (allocation.Batch m × Bool) × Bool => p.2) hSlot
    exact Subtype.ext (Prod.ext hOccurrence (Prod.ext hShifted hSign))
  have hSurj : Function.Surjective map := by
    intro u
    let d : BatchLeafDemand (requests := requests) := (u.val, (slots v).1.2, (slots v).2)
    have hParent : allocation.batchLeafParent slots d = v := by
      apply slots.injective
      rw [batchLeafParent, Equiv.apply_symm_apply]
      exact Prod.ext (Prod.ext (Finset.mem_filter.mp u.property).2 rfl) rfl
    exact ⟨⟨d, hParent⟩, Subtype.ext rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective map ⟨hMap, hSurj⟩)).trans
    (Nat.card_eq_fintype_card.trans (Fintype.card_coe uses))

theorem batchLeafParent_count {m : ℕ} {providers : Finset V}
    (slots : providers ≃ (allocation.Batch m × Bool) × Bool) (v : providers) (hB : 100 ≤ B) :
    Nat.card {d : BatchLeafDemand (requests := requests) // allocation.batchLeafParent slots d = v} ≤ B - 2 := by
  rw [allocation.batchLeafParent_fiber_card slots v]
  have hLimit := allocation.batchFor_load (slots v).1.1 hB
  omega

theorem exists_batch_leaf_selection {H : SimpleGraph W} {m : ℕ} {providers : Finset V}
    (slots : providers ≃ (allocation.Batch m × Bool) × Bool)
    (parentVertex : providers ↪ W) (reserved : W → Finset W) (hB : 100 ≤ B)
    (hLeaves : ∀ v w, w ∈ reserved v → IsLeafAt H w v)
    (hReserved : ∀ v : providers, B - 2 ≤ (reserved (parentVertex v)).card) :
    ∃ selected : BatchLeafDemand (requests := requests) ↪ W, ∀ d,
      selected d ∈ reserved (parentVertex (allocation.batchLeafParent slots d)) ∧
      IsLeafAt H (selected d) (parentVertex (allocation.batchLeafParent slots d)) := by
  classical
  let parent := parentVertex ∘ allocation.batchLeafParent slots
  apply exists_demand_leaf_selection parent reserved hLeaves
  intro w
  by_cases h : w ∈ Set.range parentVertex
  · obtain ⟨v, rfl⟩ := h
    let into (d : {d : BatchLeafDemand (requests := requests) // parent d = parentVertex v}) :
        {d : BatchLeafDemand (requests := requests) // allocation.batchLeafParent slots d = v} :=
      ⟨d.val, parentVertex.injective d.property⟩
    have hInto : Function.Injective into := fun _ _ he => Subtype.ext
      (congrArg (fun z : {d : BatchLeafDemand (requests := requests) // allocation.batchLeafParent slots d = v} => z.val) he)
    exact (Nat.card_le_card_of_injective into hInto).trans ((allocation.batchLeafParent_count slots v hB).trans (hReserved v))
  · have hEmpty : IsEmpty {d : BatchLeafDemand (requests := requests) // parent d = w} :=
      ⟨fun d => h ⟨allocation.batchLeafParent slots d.val, d.property⟩⟩
    letI := hEmpty
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

theorem request_return_pair_uses_reserved_leaves {m : ℕ} {providers : Finset V}
    (slots : providers ≃ (allocation.Batch m × Bool) × Bool) [Nonempty (allocation.Batch m)]
    (old : V → ℤ) (values : allocation.Batch m → ℤ) (r : requests)
    (p q : TwoDigitPath (allocation.batchDigit (m := m)))
    (hFirst : p.first = allocation.batchFor r true) (hSecond : p.second = allocation.batchFor r false)
    (hQFirst : q.first = allocation.batchFor r true) (hQSecond : q.second = allocation.batchFor r false)
    (hOpposite : q.orientation = -p.orientation) :
    (((p.leafRoute values).arrows ++ (q.leafRoute values).arrows).map (fun a => a.2 - a.1)).Perm
      ((requestLeafDemands r).map (fun d => coreLabel providers (ProviderTags.fromSlots slots) old
        allocation.batchDigit values (allocation.batchLeafParent slots d).val)) := by
  classical
  have hp := p.leafRoutePair_shifts q values (hFirst.trans hQFirst.symm) (hSecond.trans hQSecond.symm) hOpposite
  have hProviderLabel (d : BatchLeafDemand (requests := requests)) :
      coreLabel providers (ProviderTags.fromSlots slots) old allocation.batchDigit values (allocation.batchLeafParent slots d).val =
        (if d.2.2 then -1 else 1) * (values (allocation.batchFor (m := m) d.1.1 d.1.2) -
          if d.2.1 then allocation.batchDigit (m := m) (allocation.batchFor (m := m) d.1.1 d.1.2) else 0) := by
    let v := allocation.batchLeafParent slots d
    let pos := ((allocation.batchFor (m := m) d.1.1 d.1.2, d.2.1), d.2.2)
    have hPos : slots ⟨v.val, v.property⟩ = pos := slots.apply_symm_apply pos
    rw [ProviderTags.fromSlots_label_of_mem slots v.property]
    rw [hPos]
  simpa only [requestLeafDemands, List.map_cons, List.map_nil, hProviderLabel, hFirst, hSecond,
    Bool.false_eq_true, ite_false, ite_true, one_mul, neg_one_mul, sub_zero] using hp

theorem all_return_pairs_use_reserved_leaves {m : ℕ} {providers : Finset V}
    (slots : providers ≃ (allocation.Batch m × Bool) × Bool) [Nonempty (allocation.Batch m)]
    (old : V → ℤ) (values : allocation.Batch m → ℤ) (rs : List requests)
    (path : requests → Bool → TwoDigitPath (allocation.batchDigit (m := m)))
    (hFirst : ∀ r s, (path r s).first = allocation.batchFor r true)
    (hSecond : ∀ r s, (path r s).second = allocation.batchFor r false)
    (hOpposite : ∀ r, (path r false).orientation = -(path r true).orientation) :
    ((rs.flatMap (fun r => ((path r true).leafRoute values).arrows ++ ((path r false).leafRoute values).arrows)).map
      (fun a => a.2 - a.1)).Perm
      ((rs.flatMap requestLeafDemands).map (fun d => coreLabel providers (ProviderTags.fromSlots slots) old
        allocation.batchDigit values (allocation.batchLeafParent slots d).val)) := by
  rw [List.map_flatMap, List.map_flatMap]
  apply List.Perm.flatMap_left
  intro r hr
  exact allocation.request_return_pair_uses_reserved_leaves slots old values r (path r true) (path r false)
    (hFirst r true) (hSecond r true) (hFirst r false) (hSecond r false) (hOpposite r)

end ProviderAllocation

end HarmoniousTrees.Compact
