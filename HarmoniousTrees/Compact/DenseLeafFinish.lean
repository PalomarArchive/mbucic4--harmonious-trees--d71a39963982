module

public import HarmoniousTrees.LeafMatching
public import HarmoniousTrees.DenseMatching

@[expose] public section

/-! Restore the pending leaves from a perfect sum matching on the three residual sets. -/

open Finset
open scoped Classical

namespace HarmoniousTrees.CompactDense

open DenseExact

variable {V : Type*} {G : SimpleGraph V} {n : ℕ} [NeZero n]

theorem rainbow_from_dense_leaf_matching (pending : Set V) (parent : pending → (pendingᶜ : Set V))
    (hLeaf : ∀ v : pending, IsLeafAt G v.val (parent v).val)
    (old : (pendingᶜ : Set V) → ZMod n) (hInj : Function.Injective old)
    (hOld : HasDistinctEdgeSums (G.induce pendingᶜ) old) (A : Triple (ZMod n))
    (mark : pending ≃ A 0) (hMark : ∀ v, old (parent v) = (mark v).val)
    (hUnused : (A 1 : Set (ZMod n)) = (Set.range old)ᶜ)
    (hDisjoint : ∀ z ∈ A 2, ∀ e : (G.induce pendingᶜ).edgeSet, z ≠ edgeSum old e.val)
    (hMatch : PerfectSumMatching A) :
    ∃ label : V → ZMod n, IsRainbowBijection G label ∧ ∀ v : (pendingᶜ : Set V), label v.val = old v := by
  obtain ⟨m₁,m₂,hSum⟩ := hMatch
  let rows (v : pending) := (m₁ (mark v)).val
  have hRows : Function.Injective rows := fun _ _ he =>
    mark.injective (m₁.injective (Subtype.ext he))
  have hFree (v : pending) : rows v ∉ Set.range old := by
    change rows v ∈ (Set.range old)ᶜ
    rw [← hUnused]
    exact (m₁ (mark v)).property
  have he (v : pending) : rows v + old (parent v) = (m₂ (mark v)).val := by
    rw [add_comm,hMark,← hSum]
  have hNew : Function.Injective (fun v : pending => rows v + old (parent v)) := by
    intro v w h
    dsimp only at h
    rw [he,he] at h
    exact mark.injective (m₂.injective (Subtype.ext h))
  obtain ⟨label,hI,hE,hKeep,hFill,_⟩ := extend_injective_leaf_labelling pending parent hLeaf old hInj
    hOld rows hRows hFree hNew (fun v e => by
      rw [he]
      exact hDisjoint _ (m₂ (mark v)).property e)
  refine ⟨label,⟨⟨hI,?_⟩,hE⟩,hKeep⟩
  intro x
  by_cases hx : x ∈ Set.range old
  · obtain ⟨v,rfl⟩ := hx
    exact ⟨v,hKeep v⟩
  have hx' : x ∈ (A 1 : Set (ZMod n)) := by rw [hUnused]; exact hx
  obtain ⟨i,hi⟩ := m₁.surjective ⟨x,hx'⟩
  obtain ⟨v,rfl⟩ := mark.surjective i
  exact ⟨v,(hFill v).trans (congrArg Subtype.val hi)⟩

end HarmoniousTrees.CompactDense
