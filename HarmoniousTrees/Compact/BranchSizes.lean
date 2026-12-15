module

public import HarmoniousTrees.Compact.OrdinaryDomain
public import HarmoniousTrees.Compact.OrdinarySeed

@[expose] public section

/-! Choose the number of batches and the uniform number of ordinary
positions per batch from the dominant level size. -/

namespace HarmoniousTrees.Compact

def batchesDivisor (depth q : ℕ) := (depth+1)*3*q

def ordinaryBatchCapacity (depth q R : ℕ) := 2*batchesDivisor depth q*R

theorem choose_batch_count {d places q R : ℕ} (depth : ℕ)
    (hq : 0 < q) (hd : batchesDivisor depth q ≤ d) (hMany : d ≤ q*places) :
    ∃ b : ℕ, (depth+1)*b*3 ≤ places ∧ (depth+1)*b ≤ d ∧ R*d ≤ b*ordinaryBatchCapacity depth q R := by
  let m := batchesDivisor depth q
  let b := d/m
  have hm : 0 < m := by unfold m batchesDivisor; positivity
  have hb : 0 < b := Nat.div_pos hd hm
  have hLo : b*m ≤ d := Nat.div_mul_le_self d m
  have hHi : d ≤ 2*b*m := by
    have h := Nat.mod_lt d hm
    have he := Nat.mod_add_div d m
    rw [Nat.mul_comm m (d/m)] at he
    have hBM : m ≤ b*m := Nat.le_mul_of_pos_left _ hb
    rw [Nat.mul_assoc]
    change d % m + b*m = d at he
    omega
  have hEq : q*((depth+1)*b*3) = b*m := by unfold m batchesDivisor; ring
  refine ⟨b,Nat.le_of_mul_le_mul_left ((hEq.le.trans hLo).trans hMany) hq,?_,?_⟩
  · have h := Nat.le_mul_of_pos_left ((depth+1)*b*3) hq
    omega
  · apply (Nat.mul_le_mul_left R hHi).trans_eq
    unfold ordinaryBatchCapacity m
    ring

namespace HubProfile

attribute [local irreducible] ordinaryDepth ordinaryDenominator

def ordinaryCapacity (q L : ℕ) : ℕ :=
  ordinaryBatchCapacity ordinaryDepth q ((L+1)*(2*ordinaryDenominator))

namespace InitialOrdinaryTable

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} {p : HubProfile n G}
  {i L : ℕ} {hT : (G i).IsTree} {j : Fin p.count} {fixed : Finset (Fin (n i))}
  {shift : Fin p.count → ℤ} {C E : ℤ}
  (tab : p.InitialOrdinaryTable i L hT j fixed shift C E)

theorem unassigned_bound (hg : p.hubs i j ∈ skeletonVertices (G i))
    {P : PartialRows (ParentDepth.ofTree hT (p.hubs i j)).parent (p.hubs i j)}
    (hKeep : RoundPiece.Keeps tab.rows P) {d : ℕ}
    (hCore : (p.coreVertices i).card ≤ 2*ordinaryDenominator*d) :
    (tab.active \ P.used.toFinset).card ≤ (L+1)*(2*ordinaryDenominator)*d := by
  have hSub : tab.active \ P.used.toFinset ⊆ p.lightAmbient i L (g := p.hubs i j) hT := by
    intro v hv
    obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hv
    exact (tab.active_mem hg ha).resolve_right (fun h =>
      hn (List.mem_toFinset.mpr (hKeep _ ((tab.use v).mpr (.inr h))).1))
  rw [Nat.mul_assoc]
  exact (Finset.card_le_card hSub).trans
    ((p.lightAmbient_card i L hT hg).trans (Nat.mul_le_mul_left _ hCore))

end InitialOrdinaryTable

end HubProfile
end HarmoniousTrees.Compact
