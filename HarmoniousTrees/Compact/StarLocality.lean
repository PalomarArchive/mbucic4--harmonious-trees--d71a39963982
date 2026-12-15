module

public import HarmoniousTrees.Compact.StarThinning
public import HarmoniousTrees.Compact.PairedProductLaw

@[expose] public section

/-! Thinning and removing retained positions preserve local dependence. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {G C : Type*} [Fintype G] [DecidableEq G] [Fintype C]

def starInputSites (sitesA sitesD : G → Finset G) (π : G ≃ G) (x : G) : Finset G :=
  insert x (sitesA x ∪ sitesD (π x))

def starSample (A D : (G → C) → Finset G) (π : G ≃ G) (x : G → C × Bool) : Finset G :=
  starPositions A D π (splitProductDraw x)

def starFreeLabels (A D : (G → C) → Finset G) (π : G ≃ G) (x : G → C × Bool) : Finset G :=
  univ \ (A (splitProductDraw x).1 ∪ starSample A D π x)

def starFreeColours (A D : (G → C) → Finset G) (π : G ≃ G) (x : G → C × Bool) : Finset G :=
  univ \ (D (splitProductDraw x).1 ∪ (starSample A D π x).map π.toEmbedding)

theorem star_eligibility_lower {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω)
    (A D : Ω → Finset G) (π : G ≃ G) {p a d : ℝ}
    (hA : ∀ x, μ.probability (fun s => x ∈ A s) ≤ a)
    (hD : ∀ x, μ.probability (fun s => x ∈ D s) ≤ d)
    (hRoom : p+a+d ≤ 1) (x : G) : p ≤ μ.probability (starEligible A D π x) := by
  have hUnion := (FiniteLaw.probability_or_le μ (fun s => x ∈ A s) (fun s => π x ∈ D s)).trans
    (add_le_add (hA x) (hD (π x)))
  have hEq : starEligible A D π x = (fun s => ¬(x ∈ A s ∨ π x ∈ D s)) := by
    funext s
    exact propext (by unfold starEligible; tauto)
  rw [hEq,FiniteLaw.probability_not]
  linarith

theorem star_input_site_uses (sitesA sitesD : G → Finset G) (π : G ≃ G) {Ka Kd : ℕ}
    (hA : ∀ s, ((univ : Finset G).filter (fun x => s ∈ sitesA x)).card ≤ Ka)
    (hD : ∀ s, ((univ : Finset G).filter (fun x => s ∈ sitesD x)).card ≤ Kd)
    (s : G) : ((univ : Finset G).filter (fun x => s ∈ starInputSites sitesA sitesD π x)).card ≤ 1+Ka+Kd := by
  let SA := (univ : Finset G).filter (fun x => s ∈ sitesA x)
  let SD := ((univ : Finset G).filter (fun x => s ∈ sitesD x)).map π.symm.toEmbedding
  have hSub : (univ : Finset G).filter (fun x => s ∈ starInputSites sitesA sitesD π x) ⊆ {s} ∪ SA ∪ SD := by
    intro x hx
    rcases mem_insert.mp (mem_filter.mp hx).2 with rfl | h
    · exact mem_union_left _ (mem_union_left _ (mem_singleton_self _))
    · rcases mem_union.mp h with h | h
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
      · exact mem_union_right _ (mem_map.mpr ⟨π x,mem_filter.mpr ⟨mem_univ _,h⟩,π.symm_apply_apply x⟩)
  have hS : SD.card ≤ Kd := by simpa only [SD,card_map] using hD s
  have hA' : SA.card ≤ Ka := hA s
  exact (card_le_card hSub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (by simpa using Nat.add_le_add_left hA' 1)) hS))

theorem star_sample_local (A D : (G → C) → Finset G) (sitesA sitesD : G → Finset G) (π : G ≃ G)
    (hA : ∀ u x y, (∀ s ∈ sitesA u, x s=y s) → (u ∈ A x ↔ u ∈ A y))
    (hD : ∀ u x y, (∀ s ∈ sitesD u, x s=y s) → (u ∈ D x ↔ u ∈ D y))
    (u : G) (x y : G → C × Bool) (h : ∀ s ∈ starInputSites sitesA sitesD π u, x s=y s) :
    (u ∈ starSample A D π x ↔ u ∈ starSample A D π y) ∧
      (u ∈ starFreeLabels A D π x ↔ u ∈ starFreeLabels A D π y) ∧
      (π u ∈ starFreeColours A D π x ↔ π u ∈ starFreeColours A D π y) := by
  have hAx := hA u (splitProductDraw x).1 (splitProductDraw y).1
    (fun s hs => congrArg Prod.fst (h s (mem_insert_of_mem (mem_union_left _ hs))))
  have hDx := hD (π u) (splitProductDraw x).1 (splitProductDraw y).1
    (fun s hs => congrArg Prod.fst (h s (mem_insert_of_mem (mem_union_right _ hs))))
  have hCoin : (splitProductDraw x).2 u=(splitProductDraw y).2 u :=
    congrArg Prod.snd (h u (mem_insert_self _ _))
  have hTest (z : G → C × Bool) : u ∈ starSample A D π z ↔
      starEligible A D π u (splitProductDraw z).1 ∧ (splitProductDraw z).2 u=true :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have hJ : u ∈ starSample A D π x ↔ u ∈ starSample A D π y := by
    simp only [hTest,starEligible,hCoin,hAx,hDx]
  refine ⟨hJ,?_,?_⟩
  · simp only [starFreeLabels,mem_sdiff,mem_univ,true_and,mem_union,hAx,hJ]
  · simp only [starFreeColours,mem_sdiff,mem_univ,true_and,mem_union,mem_map_equiv,Equiv.symm_apply_apply,hDx,hJ]

end

end HarmoniousTrees.CompactDense
