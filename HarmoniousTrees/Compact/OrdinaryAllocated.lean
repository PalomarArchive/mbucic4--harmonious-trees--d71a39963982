module

public import HarmoniousTrees.Compact.OrdinaryInitialAllocation
public import HarmoniousTrees.Compact.ProfileRankSeed
public import HarmoniousTrees.Compact.OrdinaryProfile

@[expose] public section

/-! On a growing skeleton with few heavy parents, construct the initial rows
and a disjoint supply of bounded places for every sufficiently large tree. -/

namespace HarmoniousTrees.Compact.HubProfile

open RankedAffine Filter BoundedSkeletonResidues
open scoped Classical

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G)

attribute [local irreducible] ordinaryDepth ordinaryDenominator

def OrdinaryAllocated (i L : ℕ) (hT : (G i).IsTree) (j : Fin p.count)
    (shift : Fin p.count → ℤ) (C saved M : ℕ) : Prop :=
  letI : Fintype (skeletonVertices (G i)) := Fintype.ofFinite _
  ∃ hHub : ∀ a, p.hubs i a ∈ skeletonVertices (G i),
  ∃ (H ends : Finset (skeletonVertices (G i))) (r : ℕ),
  ∃ hH : ∀ v : skeletonVertices (G i), v ∈ H ↔ v.val ∈ p.distinguished i L,
    let g := p.hubs i j
    let P := ParentDepth.ofTree hT g
    let closed := ParentDepth.ofTree_skeleton_closed hT (hHub j)
    let Q := ParentDepth.skeletonOrientation hT (hHub j)
    let D := Q.trunk H ends
    let hHg : Q.root ∈ H := (hH _).mpr (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩))
    let hD : Q.root ∈ D := Q.terminals_in_trunk (Finset.mem_union_left _ hHg)
    let d := (Finset.univ.filter (fun v => Q.layer hD v = r)).card
    let K := ordinaryHullLimit L
    let main := D.image Subtype.val
    let mainRoot : P.root ∈ main := Finset.mem_image_of_mem Subtype.val hD
    let h := (p.offHubVertices i).card
    let B := ordinaryMagnitudeBound p.count 0+C
    (∀ v, Q.layer hD v ≤ ordinaryDepth) ∧ r ≤ ordinaryDepth ∧
    (p.coreVertices i).card ≤ 2*ordinaryDenominator*d ∧ M ≤ d ∧
    (
    (r = 0 ∧ ∃ retained : Finset (skeletonVertices (G i) × ℕ),
      ∃ hSplit : Q.root ∈ Q.splitVertices D H,
        let fixed := (Q.fixedShort hSplit).image Subtype.val
        ∃ table : p.InitialOrdinaryTable i L hT j fixed shift
          (((5*B)*h+1 : ℕ):ℤ) ((B*h : ℕ):ℤ),
        ∃ A : ReservedPlaces retained table.requests.claims.length saved,
          retained ⊆ Q.pathPlaces hSplit ∧ d ≤ 800*A.remaining.card ∧
          (∀ s ∈ retained, (P.sideHull mainRoot (P.fullWindow (hHub j) closed s)).card ≤ K ∧
            P.sideHull mainRoot (P.fullWindow (hHub j) closed s) ⊆ p.lightAmbient i L (g := g) hT) ∧
          (retained : Set (skeletonVertices (G i) × ℕ)).PairwiseDisjoint (P.fullWindow (hHub j) closed)) ∨
    (0 < r ∧ ∃ retained : Finset (Fin (n i)), ∃ blocks : SiblingBlocks retained P.parent 8,
      let fixed := (P.priorCore (hHub j) closed D hD r).image Subtype.val
      ∃ table : p.InitialOrdinaryTable i L hT j fixed shift
        (((5*B)*h+1 : ℕ):ℤ) ((B*h : ℕ):ℤ),
      ∃ A : ReservedPlaces blocks.blocks table.requests.claims.length saved,
        (∀ v ∈ retained, (P.descendantSet v).card ≤ K ∧ P.parent v ∈ fixed ∧ P.layer mainRoot v = r ∧
          v ∈ skeletonVertices (G i) ∧ P.descendantSet v ⊆ p.lightAmbient i L (g := g) hT) ∧
        (retained : Set (Fin (n i))).PairwiseDisjoint P.descendantSet ∧ d ≤ 800*A.remaining.card))

set_option maxHeartbeats 800000 in
theorem eventually_ordinary_allocated (hn : Tendsto n atTop atTop) (hTree : ∀ i, (G i).IsTree)
    (hGrowing : Tendsto (fun i => Nat.card (skeletonVertices (G i))) atTop atTop)
    (hFew : p.SmallHeavy) (j : Fin p.count) (shift : Fin p.count → ℤ)
    (hZero : shift j=0) (hInj : Function.Injective shift)
    (hAvoid : ∀ {a b}, a ≠ j → b ≠ j → a ≠ b → ∀ c, shift a+shift b ≠ shift c)
    (hPair : ∀ {a b c d}, a ≠ j → b ≠ j → c ≠ j → d ≠ j → a ≠ b → c ≠ d →
      shift a+shift b = shift c+shift d → SameEndpoints (a,b) (c,d))
    (C saved : ℕ) (hC : ∀ a, |shift a| ≤ (C:ℤ)) (hSaved : saved ≤ 1) :
    ∃ L, ∀ M, ∀ᶠ i in atTop, p.OrdinaryAllocated i L (hTree i) j shift C saved M := by
  classical
  obtain ⟨L,hTrunk⟩ := p.eventually_ordinary_trunk hn hTree hGrowing hFew j 10000
  refine ⟨L,fun M => ?_⟩
  filter_upwards [hTrunk,p.eventually_hubs_in_skeleton hn,
    hGrowing.eventually_ge_atTop (2*ordinaryDenominator*M)] with i hT hHub hM
  letI : Fintype (skeletonVertices (G i)) := Fintype.ofFinite _
  obtain ⟨hr,H,ends,r,hg,hH,hR,_,hEnds,hLayers,hDom,hLarge,hCore⟩ := hT
  let child := orientationChild i (hTree i) (p.hubs i j)
  let initial : RankedPartial (p.hubs i j) child (p.hubVertices i) (p.hubVertices i) ∅ :=
    RankedPartial.prescribe _ _ _ _ (embeddedHubLabel (p.hubs i) shift)
      ((embeddedHubLabel_apply (p.hubs i) shift j).trans hZero)
      (embeddedHubKeyValues_injective (p.hubs i) shift j hInj hAvoid hPair)
  have hInitial : initial.label ∘ p.hubs i=shift :=
    funext (fun a => embeddedHubLabel_apply (p.hubs i) shift a)
  have hSize := (p.coreVertices_card i).le.trans hCore
  have hD := Nat.le_of_mul_le_mul_left (hM.trans hCore)
    (Nat.mul_pos (by decide : 0 < 2) ordinaryDenominator_pos)
  have hAlloc := p.ordinary_initial_allocation i L (hTree i) j hHub H ends r hH initial C
    (fun a => by rw [show initial.label (p.hubs i a)=shift a from congrFun hInitial a]; exact hC a)
    saved hSaved hEnds hDom hSize hLarge
  rw [hInitial] at hAlloc
  exact ⟨hHub,H,ends,r,hH,hLayers,hR,hSize,hD,hAlloc⟩

theorem eventually_ordinary_one_hub_allocated (hn : Tendsto n atTop atTop) (hTree : ∀ i, (G i).IsTree)
    (hGrowing : Tendsto (fun i => Nat.card (skeletonVertices (G i))) atTop atTop)
    (hFew : p.SmallHeavy) (hk : p.count=1) (j : Fin p.count) :
    ∃ L, ∀ M, ∀ᶠ i in atTop, p.OrdinaryAllocated i L (hTree i) j (fun _ => 0) 0 0 M := by
  have hOnly (a : Fin p.count) : a=j := Fin.ext (by omega)
  exact p.eventually_ordinary_allocated hn hTree hGrowing hFew j (fun _ => 0) rfl
    (fun a b _ => (hOnly a).trans (hOnly b).symm)
    (fun {a _} h => (h (hOnly a)).elim) (fun {a _ _ _} h => (h (hOnly a)).elim)
    0 0 (by simp) (by decide)

theorem eventually_ordinary_multi_hub_allocated (hn : Tendsto n atTop atTop) (hTree : ∀ i, (G i).IsTree)
    (hGrowing : Tendsto (fun i => Nat.card (skeletonVertices (G i))) atTop atTop)
    (hFew : p.SmallHeavy) (labels : MultiHubLabels p.limit) :
    ∃ L, ∀ M, ∀ᶠ i in atTop,
      p.OrdinaryAllocated i L (hTree i) labels.root labels.label labels.B 1 M := by
  refine p.eventually_ordinary_allocated hn hTree hGrowing hFew labels.root labels.label labels.zero
    labels.injective labels.sumAvoids labels.sumDistinct labels.B 1 ?_ le_rfl
  intro a
  by_cases hr : a=labels.root
  · rw [hr,labels.zero,abs_zero]
    exact Int.natCast_nonneg _
  by_cases hp : a=labels.positive
  · rw [hp,labels.positiveShift,abs_of_nonneg (Int.natCast_nonneg _)]
  obtain ⟨h₁,h₂⟩ := labels.negativeRange a hr hp
  exact abs_le.mpr ⟨h₁.le,h₂.le.trans (Int.natCast_nonneg _)⟩

end HarmoniousTrees.Compact.HubProfile
