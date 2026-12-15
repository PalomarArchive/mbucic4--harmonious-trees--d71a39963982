module

public import HarmoniousTrees.Compact.InitialOrdinaryTable
public import HarmoniousTrees.Compact.OrdinaryPlaces

@[expose] public section

/-! Combine the dominant graph geometry with its actual initial labels
and the exact repair-place allocation. -/

namespace HarmoniousTrees.Compact.HubProfile

open RankedAffine
open scoped Classical

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G)

attribute [local irreducible] ordinaryDepth ordinaryDenominator

theorem ordinary_initial_allocation (i L : ℕ) (hT : (G i).IsTree) (j : Fin p.count)
    (hHub : ∀ j, p.hubs i j ∈ skeletonVertices (G i))
    [Fintype (skeletonVertices (G i))]
    (H ends : Finset (skeletonVertices (G i))) (r : ℕ)
    (hH : ∀ v : skeletonVertices (G i), v ∈ H ↔ v.val ∈ p.distinguished i L)
    (initial : RankedPartial (p.hubs i j) (orientationChild i hT (p.hubs i j))
      (p.hubVertices i) (p.hubVertices i) ∅)
    (C : ℕ) (hC : ∀ j', |initial.label (p.hubs i j')| ≤ (C:ℤ)) (saved : ℕ) (hSaved : saved ≤ 1) :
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
    (ordinaryDepth+1)*ends.card ≤ D.card →
    ordinaryDepth*(H.card+(Finset.univ.filter (fun v => Q.layer hD v < r)).card) ≤ d →
    (p.coreVertices i).card ≤ 2*ordinaryDenominator*d →
    10000 ≤ d →
    (r = 0 ∧ ∃ retained : Finset (skeletonVertices (G i) × ℕ),
      ∃ hSplit : Q.root ∈ Q.splitVertices D H,
        let fixed := (Q.fixedShort hSplit).image Subtype.val
        ∃ table : p.InitialOrdinaryTable i L hT j fixed (initial.label ∘ p.hubs i)
          (((5*B)*h+1 : ℕ):ℤ) ((B*h : ℕ):ℤ),
        ∃ A : ReservedPlaces retained table.requests.claims.length saved,
          retained ⊆ Q.pathPlaces hSplit ∧ d ≤ 800*A.remaining.card ∧
          (∀ s ∈ retained, (P.sideHull mainRoot (P.fullWindow (hHub j) closed s)).card ≤ K ∧
            P.sideHull mainRoot (P.fullWindow (hHub j) closed s) ⊆ p.lightAmbient i L (g := g) hT) ∧
          (retained : Set (skeletonVertices (G i) × ℕ)).PairwiseDisjoint (P.fullWindow (hHub j) closed)) ∨
    (0 < r ∧ ∃ retained : Finset (Fin (n i)), ∃ blocks : SiblingBlocks retained P.parent 8,
      let fixed := (P.priorCore (hHub j) closed D hD r).image Subtype.val
      ∃ table : p.InitialOrdinaryTable i L hT j fixed (initial.label ∘ p.hubs i)
        (((5*B)*h+1 : ℕ):ℤ) ((B*h : ℕ):ℤ),
      ∃ A : ReservedPlaces blocks.blocks table.requests.claims.length saved,
        (∀ v ∈ retained, (P.descendantSet v).card ≤ K ∧ P.parent v ∈ fixed ∧ P.layer mainRoot v = r ∧
          v ∈ skeletonVertices (G i) ∧ P.descendantSet v ⊆ p.lightAmbient i L (g := g) hT) ∧
        (retained : Set (Fin (n i))).PairwiseDisjoint P.descendantSet ∧ d ≤ 800*A.remaining.card) := by
  classical
  intro g P closed Q D hHg hD d K main mainRoot h B hEnds hDom hCore hLarge
  have hDist : H.image Subtype.val = p.distinguished i L := by
    ext v
    constructor
    · intro hv
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
      exact (hH w).mp hw
    · intro hv
      let w : skeletonVertices (G i) := ⟨v,
        (p.core_mem_iff i v).mp (p.distinguished_subset_core i L hHub hv)⟩
      exact Finset.mem_image_of_mem Subtype.val ((hH w).mpr hv)
  have hLift (F : Finset (skeletonVertices (G i))) : F.image Subtype.val ⊆ p.coreVertices i := by
    intro v hv
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hv
    exact (p.core_mem_iff i _).mpr w.property
  rcases p.select_ordinary_places i L hT j hHub H ends r hH hEnds hDom hCore (le_trans (by decide : 1000 ≤ 10000) hLarge) with
    ⟨hr,ret,hSplit,hRet,hRCount,hFixCount,hHull,hDis⟩|⟨hr,ret,hHull,hDis,blocks,hRCount⟩
  · let fixed := (Q.fixedShort hSplit).image Subtype.val
    have hSub : p.distinguished i L ⊆ fixed := by
      rw [← hDist]
      exact Finset.image_subset_image (fun v hv => Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ hv)))
    obtain ⟨tab⟩ := p.exists_initial_ordinary_table i L hT j (hHub j) fixed (hLift _) hSub initial C hC
    have hFix : ordinaryDepth*fixed.card ≤ 300*d := by
      dsimp only [fixed]
      rw [Finset.card_image_of_injective _ Subtype.val_injective]
      exact hFixCount
    obtain ⟨A,hA⟩ := closing_places_after_repairs ret hLarge hFix hRCount tab.repairCount hSaved
    exact Or.inl ⟨hr,ret,hSplit,tab,A,hRet,hA,hHull,hDis⟩
  · let fixed := (P.priorCore (hHub j) closed D hD r).image Subtype.val
    have hSub : p.distinguished i L ⊆ fixed := by
      rw [← hDist]
      apply Finset.image_subset_image
      intro v hv
      have hd : v ∈ D := Q.terminals_in_trunk (Finset.mem_union_left _ hv)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((Q.layer_zero_iff hD v).mpr hd).symm ▸ hr⟩
    obtain ⟨tab⟩ := p.exists_initial_ordinary_table i L hT j (hHub j) fixed (hLift _) hSub initial C hC
    have hFix₀ : ordinaryDepth*fixed.card ≤ d := by
      dsimp only [fixed]
      rw [Finset.card_image_of_injective _ Subtype.val_injective]
      exact (Nat.mul_le_mul_left _ (Nat.le_add_left _ H.card)).trans hDom
    obtain ⟨A,hA⟩ := closing_places_after_repairs blocks.blocks hLarge
      (hFix₀.trans (by omega)) hRCount tab.repairCount hSaved
    exact Or.inr ⟨hr,ret,blocks,tab,A,hHull,hDis,hA⟩

end HarmoniousTrees.Compact.HubProfile
