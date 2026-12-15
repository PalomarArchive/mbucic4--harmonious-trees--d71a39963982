module

public import HarmoniousTrees.Compact.OrdinaryLightProfile
public import HarmoniousTrees.Compact.BranchGeometry
public import HarmoniousTrees.Compact.TrunkGeometry
public import HarmoniousTrees.Compact.PlaceSchedule

@[expose] public section

/-! Select a dominant family of path windows or sibling branches in each
large tree of the ordinary hub profile. -/

namespace HarmoniousTrees.Compact.ParentDepth

variable {V : Type*} [Fintype V] [DecidableEq V] (P : ParentDepth V)
  {core : Set V} [Fintype core] (hRoot : P.root ∈ core) (hClosed : ∀ v ∈ core, P.parent v ∈ core)

theorem original_trunk_parent (H ends : Finset core)
    (v : V) (hv : v ∈ ((P.restrict core hRoot hClosed).trunk H ends).image Subtype.val)
    (hp : 0 < P.depth v) :
    P.parent v ∈ ((P.restrict core hRoot hClosed).trunk H ends).image Subtype.val := by
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
  exact Finset.mem_image_of_mem Subtype.val ((P.restrict core hRoot hClosed).trunk_parent hw hp)

noncomputable def priorCore (trunk : Finset core) (hg : (P.restrict core hRoot hClosed).root ∈ trunk) (i : ℕ) :
    Finset core :=
  Finset.univ.filter (fun v => (P.restrict core hRoot hClosed).layer hg v < i)

theorem priorCore_parent (trunk : Finset core)
    (hg : (P.restrict core hRoot hClosed).root ∈ trunk)
    (hTrunk : ∀ v ∈ trunk, 0 < (P.restrict core hRoot hClosed).depth v →
      (P.restrict core hRoot hClosed).parent v ∈ trunk)
    {i : ℕ} {v : core} (hv : v ∈ P.priorCore hRoot hClosed trunk hg i)
    (hp : 0 < P.depth v.val) :
    (P.restrict core hRoot hClosed).parent v ∈ P.priorCore hRoot hClosed trunk hg i := by
  let Q := P.restrict core hRoot hClosed
  have hL := (Finset.mem_filter.mp hv).2
  change Q.layer hg v < i at hL
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  change Q.layer hg (Q.parent v) < i
  by_cases h : v ∈ trunk
  · exact ((Q.layer_zero_iff hg (Q.parent v)).mpr (hTrunk v h hp)).symm ▸
      (show 0 < i from Nat.zero_lt_of_lt hL)
  · have hPar := Q.layer_parent hg h
    omega

end HarmoniousTrees.Compact.ParentDepth

namespace HarmoniousTrees.Compact.HubProfile

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (profile : HubProfile n G)

attribute [local irreducible] ordinaryDepth ordinaryDenominator

def ordinaryHullLimit (L : ℕ) : ℕ :=
  800*(L+1)*(2*ordinaryDenominator)

theorem select_ordinary_places (i L : ℕ) (hT : (G i).IsTree) (j : Fin profile.count)
    (hHub : ∀ j, profile.hubs i j ∈ skeletonVertices (G i))
    [Fintype (skeletonVertices (G i))]
    (H ends : Finset (skeletonVertices (G i))) (r : ℕ)
    (hH : ∀ v : skeletonVertices (G i), v ∈ H ↔ v.val ∈ profile.distinguished i L) :
    let g := profile.hubs i j
    let P := ParentDepth.ofTree hT g
    let Q := ParentDepth.skeletonOrientation hT (hHub j)
    let D := Q.trunk H ends
    let hHg : Q.root ∈ H := (hH _).mpr (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩))
    let hD : Q.root ∈ D := Q.terminals_in_trunk (Finset.mem_union_left _ hHg)
    let d := (Finset.univ.filter (fun v => Q.layer hD v = r)).card
    let K := ordinaryHullLimit L
    let ambient := profile.lightAmbient i L (g := g) hT
    let main := D.image Subtype.val
    let mainRoot : P.root ∈ main := Finset.mem_image_of_mem Subtype.val hD
    (ordinaryDepth+1)*ends.card ≤ D.card →
    ordinaryDepth*(H.card+(Finset.univ.filter (fun v => Q.layer hD v < r)).card) ≤ d →
    (profile.coreVertices i).card ≤ 2*ordinaryDenominator*d →
    1000 ≤ d →
    (r = 0 ∧ ∃ retained : Finset (skeletonVertices (G i) × ℕ),
      ∃ hSplit : Q.root ∈ Q.splitVertices D H,
        retained ⊆ Q.pathPlaces hSplit ∧ d ≤ 400*retained.card ∧
        ordinaryDepth*(Q.fixedShort hSplit).card ≤ 300*d ∧
        (∀ s ∈ retained, (P.sideHull mainRoot (P.fullWindow (hHub j)
          (ParentDepth.ofTree_skeleton_closed hT (hHub j)) s)).card ≤ K ∧
          P.sideHull mainRoot (P.fullWindow (hHub j) (ParentDepth.ofTree_skeleton_closed hT (hHub j)) s) ⊆ ambient) ∧
        (retained : Set (skeletonVertices (G i) × ℕ)).PairwiseDisjoint
          (P.fullWindow (hHub j) (ParentDepth.ofTree_skeleton_closed hT (hHub j)))) ∨
    (0 < r ∧ ∃ retained : Finset (Fin (n i)),
      (∀ v ∈ retained, (P.descendantSet v).card ≤ K ∧
        P.parent v ∈ (P.priorCore (hHub j) (ParentDepth.ofTree_skeleton_closed hT (hHub j)) D hD r).image Subtype.val ∧
        P.layer mainRoot v = r ∧ v ∈ skeletonVertices (G i) ∧ P.descendantSet v ⊆ ambient) ∧
      (retained : Set (Fin (n i))).PairwiseDisjoint P.descendantSet ∧
      ∃ blocks : SiblingBlocks retained P.parent 8, d ≤ 400*blocks.blocks.card) := by
  classical
  intro g P Q D hHg hD d K ambient main mainRoot hEnds hDom hCore hLarge
  let closed := ParentDepth.ofTree_skeleton_closed hT (hHub j)
  have hAmbient : ambient.card ≤ (L+1)*(profile.coreVertices i).card :=
    profile.lightAmbient_card i L hT (hHub j)
  have hMainCore : main ⊆ profile.coreVertices i := by
    rintro v hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    exact (profile.core_mem_iff i _).mpr w.property
  have hDist : profile.distinguished i L ⊆ main := by
    intro w hw
    let v : skeletonVertices (G i) := ⟨w,
      (profile.core_mem_iff i _).mp (profile.distinguished_subset_core i L hHub hw)⟩
    exact Finset.mem_image_of_mem Subtype.val (Q.terminals_in_trunk
      (Finset.mem_union_left _ ((hH v).mpr hw)))
  have hLight (v : Fin (n i)) (hv : v ∉ profile.coreVertices i) :
      v ∈ Finset.univ \ profile.coreVertices i ∧ P.parent v ∈ profile.coreVertices i :=
    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hv⟩,(profile.parent_leaf i hT (hHub j) hv).2⟩
  have hRootCard : 2*ambient.card ≤ (K/400)*d := by
    have hh := Nat.mul_le_mul_left (2*(L+1)) hCore
    have ha := Nat.mul_le_mul_left 2 hAmbient
    apply ha.trans
    calc
      2*((L+1)*(profile.coreVertices i).card) = (2*(L+1))*(profile.coreVertices i).card := by ring
      _ ≤ (2*(L+1))*(2*ordinaryDenominator*d) := hh
      _ = (K/400)*d := by
        have he : K = 400*(2*(L+1)*(2*ordinaryDenominator)) := by dsimp [K,ordinaryHullLimit]; ring
        rw [he,Nat.mul_div_cancel_left _ (by decide : 0 < 400)]
        ring
  by_cases hR : r = 0
  · have hNE : (Finset.univ.filter (fun v => Q.layer hD v = r)) = D := by
      ext v
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,hR,Q.layer_zero_iff]
    have hDCard : d = D.card := congrArg Finset.card hNE
    let hSplit : Q.root ∈ Q.splitVertices D H := Finset.mem_union_left _ (Finset.mem_union_left _ hHg)
    have hDH : ordinaryDepth*H.card ≤ D.card := by
      rw [← hDCard]
      exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans hDom
    have hSize := Q.trunk_case_budget H ends hHg H.card le_rfl hDH hEnds (hDCard ▸ hLarge)
    have hAvg : 2*ambient.card ≤ (K+1)*(Q.pathPlaces hSplit).card := by
      apply hRootCard.trans
      rw [hDCard]
      have hh := Nat.mul_le_mul_left (K/400) hSize.2
      refine hh.trans ?_
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left (K/400) (by decide : 200 ≤ 400)).trans
        ((Nat.div_mul_le_self K 400).trans (Nat.le_succ _)))
    have hWindow (s : skeletonVertices (G i) × ℕ) (hs : s ∈ Q.pathPlaces hSplit) :
        P.sideHull mainRoot (P.fullWindow (hHub j) closed s) ⊆ ambient := by
      apply P.sideHull_in_lightPool mainRoot hMainCore hDist _ hLight
      have hEq : H.image Subtype.val = profile.distinguished i L := by
        ext x
        constructor
        · rintro he
          obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp he
          exact (hH w).mp hw
        · intro hx
          let w : skeletonVertices (G i) := ⟨x,
            (profile.core_mem_iff i _).mp (profile.distinguished_subset_core i L hHub hx)⟩
          exact Finset.mem_image_of_mem Subtype.val ((hH w).mpr hx)
      rw [← hEq]
      exact P.fullWindow_avoids_distinguished (hHub j) closed hSplit hs
    obtain ⟨ret,hRet,hCount,hBudget,hBound,hDis⟩ :=
      P.dominant_trunk_windows_in_original (hHub j) closed H ends hHg H.card le_rfl hDH hEnds
        (hDCard ▸ hLarge) ambient K hWindow hAvg
    exact Or.inl ⟨hR,ret,hSplit,hRet,hDCard.symm ▸ hCount,hDCard.symm ▸ hBudget,
      fun s hs => ⟨hBound s hs,hWindow s (hRet hs)⟩,hDis⟩
  · have hRpos : 0 < r := Nat.pos_of_ne_zero hR
    have hAvg : 2*ambient.card ≤ (K+1)*d :=
      hRootCard.trans (Nat.mul_le_mul_right _ ((Nat.div_le_self _ _).trans (Nat.le_succ _)))
    have hDom' := (Nat.mul_le_mul_left ordinaryDepth (Nat.le_add_left _ H.card)).trans hDom
    have hBelow (v : skeletonVertices (G i)) (hv : Q.layer hD v = r) :
        P.descendantSet v.val ⊆ ambient := by
      apply P.outside_branch_in_lightPool (P.original_trunk_parent (hHub j) closed H ends) hDist hLight
        ((profile.core_mem_iff i _).mpr v.property)
      rintro hIn
      obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hIn
      exact hR (hv.symm.trans ((Q.layer_zero_iff hD v).mpr ((Subtype.ext he : w = v) ▸ hw)))
    obtain ⟨ret,hRet,hHalf,hBound,hDis,hFixed,blocks,hNum⟩ :=
      P.dominant_branches_in_original (hHub j) closed D hD hRpos ambient
        (fun _ hv hPos => Q.trunk_parent hv hPos) hDom' hAvg hBelow
    have hh : ((Finset.univ.filter (fun v : skeletonVertices (G i) => Q.layer hD v = r)).image
        Subtype.val).card = d :=
      Finset.card_image_of_injective _ Subtype.val_injective
    refine Or.inr ⟨hRpos,ret,?_,hDis,blocks,hh ▸ hNum⟩
    intro v hv
    obtain ⟨a,b,c⟩ := hBound v hv
    refine ⟨a,b,c,?_⟩
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp (hRet hv)
    exact ⟨w.property,hBelow w (Finset.mem_filter.mp hw).2⟩

end HarmoniousTrees.Compact.HubProfile
