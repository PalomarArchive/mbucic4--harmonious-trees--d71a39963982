module

public import HarmoniousTrees.Compact.OrdinaryAllocated
public import HarmoniousTrees.Compact.BranchStart

@[expose] public section

/-! Pass from the allocated dominant layer to the finite sibling plan
or the remaining window case. -/

namespace HarmoniousTrees.Compact.HubProfile

open scoped Classical

attribute [local irreducible] ordinaryDepth ordinaryDenominator

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G)

def WindowAllocated (i L : ℕ) (hT : (G i).IsTree) (j : Fin p.count)
    (shift : Fin p.count → ℤ) (B saved M : ℕ) : Prop :=
  letI : Fintype (skeletonVertices (G i)) := Fintype.ofFinite _
  ∃ hHub : ∀ a, p.hubs i a ∈ skeletonVertices (G i),
  ∃ H ends : Finset (skeletonVertices (G i)),
  ∃ hH : ∀ v : skeletonVertices (G i), v ∈ H ↔ v.val ∈ p.distinguished i L,
    let g := p.hubs i j
    let P := ParentDepth.ofTree hT g
    let closed := ParentDepth.ofTree_skeleton_closed hT (hHub j)
    let Q := ParentDepth.skeletonOrientation hT (hHub j)
    let D := Q.trunk H ends
    let hHg : Q.root ∈ H := (hH _).mpr (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩))
    let hD : Q.root ∈ D := Q.terminals_in_trunk (Finset.mem_union_left _ hHg)
    let main := D.image Subtype.val
    let mainRoot : P.root ∈ main := Finset.mem_image_of_mem Subtype.val hD
    let h := (p.offHubVertices i).card
    (∀ v, P.layer mainRoot v ≤ ordinaryDepth+1) ∧
    (p.coreVertices i).card ≤ 2*ordinaryDenominator*D.card ∧ M ≤ D.card ∧
    ∃ retained : Finset (skeletonVertices (G i) × ℕ),
    ∃ hSplit : Q.root ∈ Q.splitVertices D H,
      let fixed := (Q.fixedShort hSplit).image Subtype.val
      ∃ table : p.InitialOrdinaryTable i L hT j fixed shift (((5*B)*h+1 : ℕ):ℤ) ((B*h : ℕ):ℤ),
      ∃ A : ReservedPlaces retained table.requests.claims.length saved,
        retained ⊆ Q.pathPlaces hSplit ∧ D.card ≤ 800*A.remaining.card ∧
        (∀ s ∈ retained, (P.sideHull mainRoot (P.fullWindow (hHub j) closed s)).card ≤ ordinaryHullLimit L ∧
          P.sideHull mainRoot (P.fullWindow (hHub j) closed s) ⊆ p.lightAmbient i L (g := g) hT) ∧
        (retained : Set (skeletonVertices (G i) × ℕ)).PairwiseDisjoint (P.fullWindow (hHub j) closed)

set_option maxHeartbeats 1500000 in
theorem ordinary_split (i L : ℕ) (hT : (G i).IsTree) (j : Fin p.count)
    (shift : Fin p.count → ℤ) (C saved M : ℕ) (hM : batchesDivisor ordinaryDepth 800 ≤ M)
    (h : p.OrdinaryAllocated i L hT j shift C saved M) :
    let B := ordinaryMagnitudeBound p.count 0+C
    p.WindowAllocated i L hT j shift B saved M ∨
      Nonempty (p.SiblingPlan i L hT j shift B (ordinaryHullLimit L) saved) := by
  classical
  intro B
  letI : Fintype (skeletonVertices (G i)) := Fintype.ofFinite _
  obtain ⟨hHub,H,ends,r,hH,hLayers,_,hCore,hLarge,hCase⟩ := h
  let g := p.hubs i j
  let P := ParentDepth.ofTree hT g
  let closed := ParentDepth.ofTree_skeleton_closed hT (hHub j)
  let Q := ParentDepth.skeletonOrientation hT (hHub j)
  let D := Q.trunk H ends
  have hHg : Q.root ∈ H := (hH _).mpr (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩))
  have hD : Q.root ∈ D := Q.terminals_in_trunk (Finset.mem_union_left _ hHg)
  let main := D.image Subtype.val
  have hg : P.root ∈ main := Finset.mem_image_of_mem Subtype.val hD
  have hDepth : ∀ v, P.layer hg v ≤ ordinaryDepth+1 := by
    apply (P.full_layer_bound (hHub j) closed _ D hD hLayers).2
    intro v hv
    have hNot : v ∉ p.coreVertices i := fun a => hv ((p.core_mem_iff _ _).mp a)
    exact (p.core_mem_iff _ _).mp (p.parent_leaf i hT (hHub j) hNot).2
  rcases hCase with ⟨hr,ret,hs,tab,A,hSub,hMany,hHull,hDis⟩|⟨hr,ret,blocks,tab,A,hRet,hDis,hMany⟩
  · have he : Finset.univ.filter (fun v => Q.layer hD v = r) = D := by
      ext v
      simp [hr,Q.layer_zero_iff]
    have he' := congrArg Finset.card he
    exact Or.inl ⟨hHub,H,ends,hH,hDepth,he' ▸ hCore,he' ▸ hLarge,ret,hs,tab,A,
      hSub,he' ▸ hMany,hHull,hDis⟩
  · let fixed := (P.priorCore (hHub j) closed D hD r).image Subtype.val
    let d := (Finset.univ.filter (fun v => Q.layer hD v = r)).card
    have hMain : main ⊆ fixed := by
      apply Finset.image_subset_image
      intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((Q.layer_zero_iff hD v).mpr hv).symm ▸ hr⟩
    have hIn : fixed ⊆ p.coreVertices i := by
      intro v hv
      obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hv
      exact (p.core_mem_iff i _).mpr w.property
    have hDist : p.distinguished i L ⊆ fixed := by
      intro v hv
      let w : skeletonVertices (G i) := ⟨v,
        (p.core_mem_iff i _).mp (p.distinguished_subset_core i L hHub hv)⟩
      exact hMain (Finset.mem_image_of_mem Subtype.val (Q.terminals_in_trunk
        (Finset.mem_union_left _ ((hH w).mpr hv))))
    have hClosed (v) (hv : v ∈ fixed) (hne : v ≠ g) : P.parent v ∈ fixed := by
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
      have hp : 0 < P.depth w.val := Nat.pos_of_ne_zero (fun e => hne (P.eq_root _ e))
      exact Finset.mem_image_of_mem Subtype.val (P.priorCore_parent (hHub j) closed D hD
        (fun _ hu hPos => Q.trunk_parent hu hPos) hw hp)
    have hSmall : d ≤ (p.offHubVertices i).card := by
      apply le_trans _ (Finset.card_le_card (p.core_subset_offHub i))
      rw [p.coreVertices_card,Nat.card_eq_fintype_card]
      exact Finset.card_le_univ _
    refine Or.inr ⟨⟨hHub j,fixed,main,hg,hMain,hIn,hDist,hClosed,hDepth,tab,ret,blocks,A,?_,
      hDis,d,hMany,hM.trans hLarge,hCore,hSmall⟩⟩
    intro v hv
    obtain ⟨hK,hPar,hLevel,hvCore,hLight⟩ := hRet v hv
    refine ⟨hvCore,?_,hPar,hK,hLight⟩
    intro hFix
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hFix
    have he : Q.layer hD w = r :=
      (P.restrict_layer _ (hHub j) closed D hD w).symm.trans hLevel
    exact (Nat.ne_of_lt (Finset.mem_filter.mp hw).2) he

end HarmoniousTrees.Compact.HubProfile
