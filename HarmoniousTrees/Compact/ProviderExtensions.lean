module

public import HarmoniousTrees.Compact.BatchLeaves

@[expose] public section

/-! Doubling one provider child uses one leaf at that provider and one at its
opposite. At most two such leaves are needed at either parent. -/

namespace HarmoniousTrees.Compact

namespace ProviderOpposite

variable {P Batch : Type*} (slots : P ≃ (Batch × Bool) × Bool)

def opposite (p : P) : P := slots.symm ((slots p).1, !(slots p).2)

theorem opposite_involutive : Function.Involutive (opposite slots) := by
  intro p
  simp [opposite]

theorem opposite_first (p : P) : (slots (opposite slots p)).1 = (slots p).1 := by simp [opposite]

theorem opposite_slot (p : P) : slots (opposite slots p) = ((slots p).1, !(slots p).2) := by
  exact slots.apply_symm_apply _

theorem opposite_has_no_fixed_point (p : P) : opposite slots p ≠ p := by
  intro h
  have he := congrArg (Prod.snd ∘ slots) h
  change (slots (opposite slots p)).2 = (slots p).2 at he
  rw [opposite_slot] at he
  cases hSide : (slots p).2 <;> simp [hSide] at he

variable [DecidableEq P] (extended : Finset P)

abbrev Demand := extended × Bool

def extensionParent (d : Demand extended) : P := if d.2 then opposite slots d.1.val else d.1.val

theorem extensionParent_toggle (d : Demand extended) :
    extensionParent slots extended (d.1, !d.2) = opposite slots (extensionParent slots extended d) := by
  rcases d with ⟨v, side⟩
  cases side with
  | false => rfl
  | true => exact (opposite_involutive slots v.val).symm

theorem extensionParent_fiber_le_two (v : P) :
    Nat.card {d : Demand extended // extensionParent slots extended d = v} ≤ 2 := by
  classical
  let side := fun d : {d : Demand extended // extensionParent slots extended d = v} => d.val.2
  have hSide : Function.Injective side := by
    rintro ⟨⟨p, s⟩, hp⟩ ⟨⟨q, t⟩, hq⟩ he
    have hS : s = t := he
    subst t
    have hParent : extensionParent slots extended (p, s) = extensionParent slots extended (q, s) := hp.trans hq.symm
    have hpq : p.val = q.val := by
      cases s with
      | false => exact hParent
      | true => exact (opposite_involutive slots).injective hParent
    exact Subtype.ext (Prod.ext (Subtype.ext hpq) rfl)
  simpa using Nat.card_le_card_of_injective side hSide

theorem extensionParent_fiber_opposite (v : P) :
    Nat.card {d : Demand extended // extensionParent slots extended d = opposite slots v} =
      Nat.card {d : Demand extended // extensionParent slots extended d = v} := by
  let toggle := fun d : Demand extended => (d.1, !d.2)
  let e : {d : Demand extended // extensionParent slots extended d = opposite slots v} ≃
      {d : Demand extended // extensionParent slots extended d = v} :=
    { toFun := fun d => ⟨toggle d.val, (extensionParent_toggle slots extended d.val).trans
        ((congrArg (opposite slots) d.property).trans (opposite_involutive slots v))⟩
      invFun := fun d => ⟨toggle d.val, (extensionParent_toggle slots extended d.val).trans
        (congrArg (opposite slots) d.property)⟩
      left_inv := fun d => Subtype.ext (by simp [toggle])
      right_inv := fun d => Subtype.ext (by simp [toggle]) }
  exact Nat.card_congr e

end ProviderOpposite

namespace ProviderOpposite

variable {V Batch : Type*} [DecidableEq V] [DecidableEq Batch] [Fintype Batch] [Nonempty Batch]
variable {providers : Finset V} (slots : providers ≃ (Batch × Bool) × Bool)

theorem opposite_label (old : V → ℤ) (digit values : Batch → ℤ) (v : providers) :
    coreLabel providers (ProviderTags.fromSlots slots) old digit values (opposite slots v).val =
      -coreLabel providers (ProviderTags.fromSlots slots) old digit values v.val := by
  rw [ProviderTags.fromSlots_label_of_mem _ (opposite slots v).property, ProviderTags.fromSlots_label_of_mem _ v.property]
  have he : slots ⟨(opposite slots v).val, (opposite slots v).property⟩ = ((slots v).1, !(slots v).2) := opposite_slot slots v
  rw [he]
  cases hSign : (slots v).2 <;> simp [hSign]

theorem paired_reserve_values {W : Type*} (remaining : providers → Finset W)
    (hSame : ∀ v, (remaining v).card = (remaining (opposite slots v)).card)
    (old : V → ℤ) (digit values : Batch → ℤ) (v : providers) :
    let label := coreLabel providers (ProviderTags.fromSlots slots) old digit values
    ((remaining v).toList.map (fun _ => label v.val) ++
      (remaining (opposite slots v)).toList.map (fun _ => label (opposite slots v).val)).Perm
      (List.replicate (remaining v).card [label v.val, -label v.val]).flatten := by
  intro label
  have hOpp : label (opposite slots v).val = -label v.val := opposite_label slots old digit values v
  rw [hOpp]
  have mapConstant (xs : List W) (z : ℤ) : xs.map (fun _ => z) = List.replicate xs.length z := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih, List.replicate_succ]
  rw [mapConstant, mapConstant, Finset.length_toList, Finset.length_toList, ← hSame v]
  generalize label v.val = a
  generalize (remaining v).card = n
  induction n with
  | zero => exact .nil
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, List.flatten_cons, List.nil_append]
    exact ((List.perm_middle (a := -a) (l₁ := List.replicate n a) (l₂ := List.replicate n (-a))).trans (ih.cons (-a))).cons a

end ProviderOpposite

namespace ProviderAllocation

variable {R V P W : Type*} [DecidableEq R] [DecidableEq V] [DecidableEq P]
variable {requests : Finset R} {shift : R → ℕ} {B Q M : ℕ}
variable {providerPairs : Finset P} {starts : R → Finset V} {exclude : V → Finset P}
variable (allocation : ProviderAllocation requests shift B Q M providerPairs starts exclude)

theorem exists_reserve_leaf_selection {H : SimpleGraph W} {m : ℕ} {providers : Finset V}
    (slots : providers ≃ (allocation.Batch m × Bool) × Bool) (extended : Finset providers)
    (parentVertex : providers ↪ W) (reserved : W → Finset W) (hB : 100 ≤ B)
    (hLeaves : ∀ v w, w ∈ reserved v → IsLeafAt H w v)
    (hReserved : ∀ v : providers, B ≤ (reserved (parentVertex v)).card) :
    let parent := Sum.elim (parentVertex ∘ allocation.batchLeafParent slots)
      (parentVertex ∘ ProviderOpposite.extensionParent slots extended)
    ∃ selected : (BatchLeafDemand (requests := requests) ⊕ ProviderOpposite.Demand extended) ↪ W,
      ∀ d, selected d ∈ reserved (parent d) ∧ IsLeafAt H (selected d) (parent d) := by
  classical
  let D := BatchLeafDemand (requests := requests)
  let E := ProviderOpposite.Demand extended
  let f := allocation.batchLeafParent slots
  let t := ProviderOpposite.extensionParent slots extended
  let parent := Sum.elim (parentVertex ∘ f) (parentVertex ∘ t)
  apply exists_demand_leaf_selection parent reserved hLeaves
  intro w
  by_cases hw : w ∈ Set.range parentVertex
  · obtain ⟨v, rfl⟩ := hw
    have hDigits := allocation.batchLeafParent_count slots v hB
    have hExtra := ProviderOpposite.extensionParent_fiber_le_two slots extended v
    change Nat.card {d : D // f d = v} ≤ B - 2 at hDigits
    change Nat.card {d : E // t d = v} ≤ 2 at hExtra
    have hSize := hReserved v
    change Nat.card {d : D ⊕ E // parent d = parentVertex v} ≤ _
    rw [sum_demand_fiber_card f t parentVertex v]
    calc
      _ ≤ (B - 2) + 2 := Nat.add_le_add hDigits hExtra
      _ = B := Nat.sub_add_cancel (le_trans (by decide : 2 ≤ 100) hB)
      _ ≤ _ := hSize
  · have hEmpty : IsEmpty {d : D ⊕ E // parent d = w} := ⟨fun d => by
      have he := d.property
      cases h : d.val with
      | inl p => rw [h] at he; exact hw ⟨f p, he⟩
      | inr p => rw [h] at he; exact hw ⟨t p, he⟩⟩
    letI := hEmpty
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

theorem remaining_reserve_counts_equal {H : SimpleGraph W} [DecidableEq W] {m : ℕ} {providers : Finset V}
    (slots : providers ≃ (allocation.Batch m × Bool) × Bool) (extended : Finset providers)
    (parentVertex : providers ↪ W) (reserved : W → Finset W)
    (hLeaves : ∀ v w, w ∈ reserved v → IsLeafAt H w v)
    (selected : (BatchLeafDemand (requests := requests) ⊕ ProviderOpposite.Demand extended) ↪ W)
    (hSelected : ∀ d, selected d ∈ reserved (Sum.elim (parentVertex ∘ allocation.batchLeafParent slots)
      (parentVertex ∘ ProviderOpposite.extensionParent slots extended) d))
    (hSameSize : ∀ v, (reserved (parentVertex v)).card = (reserved (parentVertex (ProviderOpposite.opposite slots v))).card)
    (v : providers) :
    (reserved (parentVertex v) \ Finset.univ.map selected).card =
      (reserved (parentVertex (ProviderOpposite.opposite slots v)) \ Finset.univ.map selected).card := by
  classical
  let f := allocation.batchLeafParent slots
  let t := ProviderOpposite.extensionParent slots extended
  let parent := Sum.elim (parentVertex ∘ f) (parentVertex ∘ t)
  rw [remaining_leaf_count parent reserved hLeaves selected hSelected,
    remaining_leaf_count parent reserved hLeaves selected hSelected, hSameSize v,
    sum_demand_fiber_card f t parentVertex v, sum_demand_fiber_card f t parentVertex (ProviderOpposite.opposite slots v)]
  congr 2
  · change Nat.card {d // allocation.batchLeafParent slots d = v} =
      Nat.card {d // allocation.batchLeafParent slots d = ProviderOpposite.opposite slots v}
    rw [allocation.batchLeafParent_fiber_card, allocation.batchLeafParent_fiber_card, ProviderOpposite.opposite_first]
  · exact (ProviderOpposite.extensionParent_fiber_opposite slots extended v).symm

end ProviderAllocation

end HarmoniousTrees.Compact
