module

public import HarmoniousTrees.Compact.WindowScales

@[expose] public section

/-! Triples of side intervals can be used by any later layer. -/

namespace HarmoniousTrees.Compact.SidePaths.Place

open TwoRootedChains

variable {V : Type*} [DecidableEq V] [Fintype V] {parent : V → V} {root : V}
  {c : ℕ} (P : Place parent c) (base : PartialRows parent root)
  {T : SimpleGraph V} (O : RootedOrientation T root) (D : ParentDepth V)

set_option maxHeartbeats 800000 in
theorem reusable_side (hPar : D.parent = parent)
    (hActual : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v)
    (hc : 0 < c) (a b : ℤ)
    (hUp : ∀ i, P.upper i ∈ base.used ∧ base.value (P.upper i) = p a b i ∧ p a b i ≠ 0)
    (hLow : ∀ i, P.lower i ∈ base.used ∧ base.value (P.lower i) = q c a b i ∧ q c a b i ≠ 0)
    (hOff : ∀ i j, 0 < j → j ≤ c → y c a b 0 (i+1) j ≠ y c a b 0 i j)
    (hLower : P.lowerVertices.Nodup) (hNew : P.newVertices.Nodup)
    (hFresh : ∀ v ∈ P.seedKeys, v ∉ base.used)
    (hFirst : ∀ i, P.first i ∉ D.heldRegion base.used.toFinset P.seedKeys.toFinset)
    (hExtra : ∃ v, v ∈ D.heldRegion base.used.toFinset P.seedKeys.toFinset ∧ v ∉ P.seedKeys)
    (keys : Finset V) (hKeys : ∀ v, v ∈ keys ↔ (∃ i, P.first i = v) ∨
        v ∈ D.heldRegion base.used.toFinset P.seedKeys.toFinset)
    (K : ℕ) (hcK : c ≤ K) (hK : keys.card ≤ 3*K) :
    ReusableClosing base keys P.lowerVertices.toFinset (windowWidth K) := by
  intro d hd H hH hB
  let B := base.scaleRows d hd
  have hu (i) : P.upper i ∈ B.used ∧ B.value (P.upper i) = p (d*a) (d*b) i := by
    refine ⟨by simpa [B] using (hUp i).1,?_⟩
    rw [p_scale,base.scaleRows_value hd (hUp i).1,(hUp i).2.1]
  have hl (i) : P.lower i ∈ B.used ∧ B.value (P.lower i) = q c (d*a) (d*b) i := by
    refine ⟨by simpa [B] using (hLow i).1,?_⟩
    rw [q_scale,base.scaleRows_value hd (hLow i).1,(hLow i).2.1]
  obtain ⟨Q,hN,hR,hS,hSize,hMem⟩ := P.prepare_held_side_data (base := B) O D hPar hActual hc
    (d*a) (d*b) (fun i => by rw [p_scale]; exact mul_ne_zero hd (hUp i).2.2)
    (by intro i j hj he; rw [y_scale,y_scale]; exact fun h => hOff i j hj he (mul_left_cancel₀ hd h))
    hu hl hLower hNew (by simpa [B] using hFresh)
    (by simpa [B] using hFirst) (by simpa [B] using hExtra)
  have he : Q.keys = keys := by
    ext v
    rw [hMem,hKeys]
    simp [B]
  have hp (i) : |p (d*a) (d*b) i| ≤ H := (hu i).2 ▸ hB _ (B.value_mem_rows (hu i).1)
  have hq (i) : |q c (d*a) (d*b) i| ≤ H := (hl i).2 ▸ hB _ (B.value_mem_rows (hl i).1)
  have hSeed (r : RawRow) (hr : r ∈ Q.group.seeds) :
      rowBound (2*K+2) (((2*K+2 : ℕ):ℤ)*H) r ∧ d ∣ r.offset :=
    seed_bound hH hcK hp hq (hS ▸ hr)
  have hNeg (o) (ho : o ∈ Q.negative) : |o| ≤ ((2*K+2 : ℕ):ℤ)*H := by
    rw [hN] at ho
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ho
    exact (u_abs _ _ _ hH hp i).trans (mul_le_mul_of_nonneg_right (by omega) hH)
  refine ⟨Q,he,hR,?_⟩
  exact (Q.small_of_seeds (3*K) (2*K+2) (by omega) d H hH (by rw [hSize,he]; exact hK)
    (fun r hr => (hSeed r hr).1) hNeg (fun r hr => (hSeed r hr).2)).mono hH (Nat.le_add_left _ _)

end HarmoniousTrees.Compact.SidePaths.Place
