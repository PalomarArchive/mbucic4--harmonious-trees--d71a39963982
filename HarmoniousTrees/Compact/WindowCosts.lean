module

public import HarmoniousTrees.Compact.WindowRun

@[expose] public section

/-! For fixed parameters, every height incurred by a window construction
is at most a constant times the off-hub vertex count. -/

namespace HarmoniousTrees.Compact

theorem windowCost_nonneg (K h r : ℕ) {C : ℤ} (hc : 0 ≤ C) : 0 ≤ windowCost K h r C := by
  have he : 0 ≤ endpointCost K h r C := by unfold endpointCost; positivity
  have hm : 0 ≤ max (endpointCost K h r C) (windowRepairCost h r (endpointCost K h r C)) :=
    le_max_of_le_left he
  unfold windowCost TrunkGap.height
  dsimp only
  positivity

theorem windowCost_linear (K B : ℕ) :
    ∃ E : ℕ, ∀ h n r : ℕ, 0 < h → n ≤ h → r ≤ h+1 →
      windowCost K n r (((5*B)*h+1 : ℕ):ℤ) ≤ (E:ℤ)*h := by
  let e := 5*B+1+(6+2*K)*(55+3*K)
  let u := 43+2*e
  let v := 7000+12*(e+u)
  refine ⟨560012+12*v,?_⟩
  intro h n r hh hn hr
  let C := (((5*B)*h+1 : ℕ):ℤ)
  let H := endpointCost K n r C
  let U := ((6*(4+n+r)+1:ℕ):ℤ)+H+H
  have h₁ : 1 ≤ (h:ℤ) := by omega
  have h₂ : (n:ℤ) ≤ h := by omega
  have h₃ : (r:ℤ) ≤ (h:ℤ)+1 := by omega
  have hA : 37+6*(n+r)+3*K ≤ (55+3*K)*h := by
    rw [Nat.add_mul]
    have := Nat.le_mul_of_pos_right (3*K) hh
    omega
  have he : H ≤ (e:ℤ)*h := by
    have hB := Nat.mul_le_mul_left (6+2*K) hA
    dsimp only [H,endpointCost,e,C]
    norm_cast
    rw [Nat.add_mul (5*B+1),Nat.add_mul (5*B),Nat.one_mul,Nat.mul_assoc (6+2*K)]
    exact Nat.add_le_add (Nat.add_le_add_left hh _) hB
  have hu : U ≤ (u:ℤ)*h := by
    dsimp only [U,u]
    push_cast
    linarith
  have hv : max H (windowRepairCost n r H) ≤ (v:ℤ)*h := by
    change max H (max U (5*((20*(64+n+r)+1:ℕ):ℤ)+6*(2*H+2*U))) ≤ _
    have h₄ : 0 ≤ (e:ℤ)*h := by positivity
    have h₅ : 0 ≤ (u:ℤ)*h := by positivity
    dsimp only [v]
    push_cast
    refine max_le ?_ (max_le ?_ ?_) <;> linarith
  change TrunkGap.height n (max H (windowRepairCost n r H)) ≤ _
  unfold TrunkGap.height
  push_cast
  linarith

theorem windowFullHeight_linear (K B M levels D E : ℕ) (A Z c : ℤ) (hc : 0 ≤ c) :
    ∃ F : ℕ, ∀ (h n r m : ℕ), 0 < h → n ≤ h → r ≤ h+1 → m ≤ D*h →
      let H := windowCost K n r (((5*B)*h+1 : ℕ):ℤ)
      let L := layerHeight m (windowWidth K) M A Z c H levels
      L+((2*(m+h) : ℕ):ℤ)+c^levels*((E*h:ℕ):ℤ) ≤ (F:ℤ)*h := by
  obtain ⟨C,hC⟩ := windowCost_linear K B
  obtain ⟨G,hG⟩ := layerHeight_linear (windowWidth K) M D C A Z c hc levels
  refine ⟨G+2*(D+1)+c.toNat^levels*E,?_⟩
  intro h n r m hh hn hr hm H L
  have hL : L ≤ (G:ℤ)*h := hG h m H hh hm (windowCost_nonneg _ _ _ (by positivity)) (hC h n r hh hn hr)
  have hm' : (m:ℤ) ≤ (D:ℤ)*h := by exact_mod_cast hm
  push_cast
  rw [Int.toNat_of_nonneg hc]
  linarith

namespace HubProfile

attribute [local irreducible] ordinaryDepth ordinaryDenominator
variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G)

namespace WindowRun

variable {p} {i L B K s : ℕ} {hT : (G i).IsTree} {j : Fin p.count}
  {shift : Fin p.count → ℤ} (S : p.WindowRun i L hT j shift B K s)

noncomputable def height : ℤ :=
  windowCost K S.tab.active.card S.tab.requests.reserve.card
    (((5*B)*(p.offHubVertices i).card+1 : ℕ):ℤ)

theorem height_nonneg : 0 ≤ S.height := windowCost_nonneg _ _ _ (by positivity)

include S in
theorem positive : 0 < (p.offHubVertices i).card :=
  Finset.card_pos.mpr ⟨_,p.core_subset_offHub i (S.inCore (S.contains (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩))))⟩

theorem reserve_size : S.tab.requests.reserve.card ≤ (p.offHubVertices i).card+1 :=
  S.tab.reserve_card.trans (Nat.add_le_add_right
    (Finset.card_le_card (S.inCore.trans (p.core_subset_offHub i))) 1)

theorem heavy_fixed : p.heavy i L ⊆ S.fixed := fun _ hv => S.contains (Finset.mem_union_right _ hv)

theorem hub_fixed (a : Fin p.count) : p.hubs i a ∈ S.fixed :=
  S.contains (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩))

end WindowRun
end HubProfile
end HarmoniousTrees.Compact
