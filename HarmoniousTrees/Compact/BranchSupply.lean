module

public import HarmoniousTrees.Compact.HubLeafReserves
public import HarmoniousTrees.Compact.TripleSupplies

@[expose] public section

/-! Reserve linear-size pools for all ordinary triples. The ambient
vertex bound also controls the number of unused leaves to protect later. -/

namespace HarmoniousTrees.Compact.HubProfile

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G)

def poolBound (K : ℕ) (A B : ℤ) : ℕ := 1+2*tripleSupply K A B

theorem ordinary_pool (i : ℕ) (hT : (G i).IsTree) (labels : MultiHubLabels p.limit)
    (hg : p.hubs i labels.root ∈ skeletonVertices (G i))
    (P : PartialRows (ParentDepth.ofTree hT (p.hubs i labels.root)).parent (p.hubs i labels.root))
    (hHub : ∀ j, p.hubs i j ∈ P.used ∧ P.value (p.hubs i j) = labels.label j)
    (target : Finset (Fin (n i))) (hUse : ∀ v ∈ P.used, v ∈ target) (hSub : target ⊆ p.offHubVertices i)
    (J : Type*) [Fintype J] (hJ : Fintype.card J ≤ (p.offHubVertices i).card)
    (K : ℕ)
    (hSupply : ∀ j, poolBound K labels.A labels.B*(p.offHubVertices i).card ≤
      leafNeighbourCount (G i) (p.hubs i j)) :
    ∃ ambient : Finset (Fin (n i)), target ⊆ ambient ∧
      ambient.card ≤ poolBound K labels.A labels.B*(p.offHubVertices i).card ∧
      (∀ v ∈ p.offHubVertices i, v ∈ ambient → v ∈ target) ∧
      Nonempty (TripleSupplies J P target ambient K labels.A labels.B 1) := by
  classical
  let h := (p.offHubVertices i).card
  let w := tripleSupply K labels.A labels.B
  have he : poolBound K labels.A labels.B*h = h+2*(w*h) := by
    unfold poolBound w
    ring
  have hCount : P.used.toFinset.card ≤ h := Finset.card_le_card (fun _ hv =>
    hSub (hUse _ (List.mem_toFinset.mp hv)))
  have hQuota (j) : w*h + P.used.toFinset.card ≤ leafNeighbourCount (G i) (p.hubs i j) := by
    apply le_trans _ (hSupply j)
    rw [he]
    omega
  obtain ⟨pos,neg,hp,hn,hN,hDis,hOut,_,hP,hNeg⟩ := p.fresh_hub_reserves i hT labels hg P hHub (w*h) hQuota
  have hW : Fintype.card J*w ≤ w*h := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hJ
  refine ⟨target ∪ (pos ∪ neg),Finset.subset_union_left,?_,?_,
    TripleSupplies.with_hubs J P target K _ _ labels.interval pos neg hP hNeg hDis
      (Disjoint.mono_right hSub hOut) (hW.trans hp.ge) (hN.imp id (hW.trans ·))⟩
  · apply (Finset.card_union_le _ _).trans
    rw [he]
    apply Nat.add_le_add (Finset.card_le_card hSub)
    exact (Finset.card_union_le _ _).trans (by omega)
  · intro v hv hu
    exact (Finset.mem_union.mp hu).resolve_right (fun hh => Finset.disjoint_left.mp hOut hh hv)

end HarmoniousTrees.Compact.HubProfile
