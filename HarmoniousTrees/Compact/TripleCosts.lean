module

public import HarmoniousTrees.Compact.ReusableClosing
public import HarmoniousTrees.Compact.OrdinaryBatchInstall

@[expose] public section

/-! One bound for all the batches of a layer, allowing either direct
interval supply from the hubs or integer scaling for one hub. -/

namespace HarmoniousTrees.Compact

def tripleSupply (K : ℕ) (A B : ℤ) := K+(A*B).toNat

def tripleSites (K M : ℕ) (A B : ℤ) := 3*K+M+tripleSupply K A B

def tripleHeight (K : ℕ) (H : ℤ) := ((K:ℤ)+1)*H

namespace PreparedClosing

open RootedChains TwoRootedChains

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base : PartialRows parent root} (P : Fin 3 → PreparedClosing base)

set_option maxHeartbeats 700000 in
theorem install_small (exposed pos neg : List V) (K M : ℕ) (c H A B : ℤ)
    (hS : ∀ i, (P i).Small K c H) (hM : exposed.length ≤ M)
    (hH : 0 ≤ H) (hBase : ∀ a ∈ base.rows.map Prod.snd, |a| ≤ H)
    (hShape : (shape P exposed (pos ++ neg).toFinset).Pairwise shapeDisjoint)
    (hExposedN : exposed.Nodup) (hPoolN : (pos ++ neg).Nodup)
    (hParents : ∀ v ∈ exposed ++ (pos ++ neg), parent v ∈ base.used)
    (hAB : 0 ≤ A*B) (hMoves : B ≠ -A)
    (hPos : ∀ v ∈ pos, base.value (parent v) = B)
    (hNeg : ∀ v ∈ neg, base.value (parent v) = -A)
    (hPlan :
      ((∀ s d : ℤ, 0 ≤ d → Nonempty (IntervalPath A B s d)) ∧
        tripleSupply K A B ≤ pos.length ∧ (A = 0 ∨ tripleSupply K A B ≤ neg.length)) ∨
      (A = 0 ∧ B = 1 ∧ pos = [] ∧ neg = [] ∧ (K.factorial:ℤ) ∣ c ∧
        ∀ v ∈ exposed, (K.factorial:ℤ) ∣ base.value (parent v)))
    (ambient : Finset V)
    (hDomain : (batch P exposed (pos ++ neg).toFinset).footprint ⊆ ambient) :
    (batch P exposed (pos ++ neg).toFinset).Installable base ambient
      (closingLayerCap ambient.card (tripleSites K M A B) (tripleHeight K H)) 0 := by
  have hk : K ≤ tripleSites K M A B := by unfold tripleSites; omega
  have hm : (K:ℤ)*H ≤ tripleHeight K H := by unfold tripleHeight; rw [add_mul,one_mul]; omega
  have hH' : H ≤ tripleHeight K H :=
    le_mul_of_one_le_left hH (by have := Nat.cast_nonneg (α := ℤ) K; omega)
  have hBase' (a) (ha : a ∈ base.rows.map Prod.snd) := (hBase a ha).trans hH'
  have hCap : (ClosingLayout.B (fun i => (P i).group) 0+A*B).toNat ≤ tripleSupply K A B := by
    have h := (hS 0).terminal.2.1
    change (((P 0).group.terminal.coeff.2:ℤ)+A*B).toNat ≤ K+(A*B).toNat
    omega
  have hCount : (∑ i : Fin 3, ((P i).group.rows.length+(P i).negative.length)) ≤ 3*K := by
    rw [Fin.sum_univ_three]
    have := (hS 0).length
    have := (hS 1).length
    have := (hS 2).length
    omega
  refine installable_from_closing P exposed pos neg hShape hExposedN hPoolN hParents
    hAB hMoves hPos hNeg ambient hDomain _ _ 0 (hH.trans hH') hBase'
    (Nat.add_le_add (Nat.add_le_add hCount hM) hCap)
    (fun i => ⟨(hS i).terminal.1.trans hk,(hS i).terminal.2.1.trans hk⟩)
    (fun i r hr => rowBound_mono hk hm ((hS i).raw r hr))
    (fun i => (hS i).terminal.2.2.trans hm)
    (fun i o ho => ((hS i).offsets o ho).trans hm) ?_
  intro S ord
  have hOrd (d) (hd : d ∈ ord) : |d| ≤ tripleHeight K H := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hd
    exact hBase' _ (base.value_mem_rows (hParents _ (List.mem_append_left _ hv)))
  rcases hPlan with ⟨hI,hP,hN⟩|⟨rfl,rfl,rfl,rfl,hD,hDiv⟩
  · exact numerical_plan_with_supply (fun i => (P i).group) ord (fun i => (P i).negative) S
      (hH.trans hH') hOrd (fun i => (P i).negative_nodup) hAB hI pos.length neg.length
      (hCap.trans hP) (hN.imp id (hCap.trans ·))
  · refine numerical_plan_without_supply (fun i => (P i).group) ord (fun i => (P i).negative) S
      (hH.trans hH') hOrd (fun i => (P i).negative_nodup) K (fun i => (hS i).terminal.2.1)
      (fun i r hr => dvd_trans hD ((hS i).divisible r hr)) ?_
    intro d hd
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hd
    exact hDiv v hv

end PreparedClosing
end HarmoniousTrees.Compact
