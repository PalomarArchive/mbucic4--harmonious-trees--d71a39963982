module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic

@[expose] public section

/-! Allocate disjoint closing groups to layers and assign the ordinary
vertices of each layer to bounded batches. -/

namespace HarmoniousTrees.Compact

theorem exists_layer_allocation {V G : Type*} [Fintype V] [Fintype G]
    {levels batches capacity : ℕ} (level : V → Fin levels)
    (hSupply : levels*batches ≤ Fintype.card G)
    (hQuota : ∀ i, Fintype.card {v : V // level v = i} ≤ batches*capacity) :
    ∃ (reserve : (Fin levels × Fin batches) ↪ G) (owner : V → Fin batches),
      ∀ i j, Fintype.card {v : V // level v = i ∧ owner v = j} ≤ capacity := by
  classical
  obtain ⟨reserve⟩ : Nonempty ((Fin levels × Fin batches) ↪ G) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hSupply)
  let pack (i : Fin levels) : {v : V // level v = i} ↪ Fin batches × Fin capacity :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hQuota i))
  let owner (v : V) : Fin batches := (pack (level v) ⟨v,rfl⟩).1
  have hOwner (i : Fin levels) (v : {v : V // level v = i}) :
      owner v.val = (pack i v).1 := by
    rcases v with ⟨v,hv⟩
    subst i
    rfl
  refine ⟨reserve,owner,fun i j => ?_⟩
  let encode (v : {v : V // level v = i ∧ owner v = j}) : Fin capacity :=
    (pack i ⟨v.val,v.property.1⟩).2
  have hInj : Function.Injective encode := by
    intro u v h
    apply Subtype.ext
    have hBoth : pack i ⟨u.val,u.property.1⟩ = pack i ⟨v.val,v.property.1⟩ := by
      apply Prod.ext _ h
      rw [← hOwner i ⟨u.val,u.property.1⟩,← hOwner i ⟨v.val,v.property.1⟩,
        u.property.2,v.property.2]
    exact congrArg (fun a : {v : V // level v = i} => a.val) ((pack i).injective hBoth)
  simpa using Fintype.card_le_of_injective encode hInj

end HarmoniousTrees.Compact
