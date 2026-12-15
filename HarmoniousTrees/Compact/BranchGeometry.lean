module

public import HarmoniousTrees.Compact.LightBranches
public import HarmoniousTrees.Compact.OrdinaryBudget

@[expose] public section

/-! Lift the dominant positive layer of the skeleton to disjoint
bounded branch blocks in the original tree. -/

namespace HarmoniousTrees.Compact.ParentDepth

variable {V : Type*} [Fintype V] [DecidableEq V] (P : ParentDepth V)

theorem dominant_branches_in_original {core : Set V} [Fintype core]
    (hRoot : P.root ∈ core) (hClosed : ∀ v ∈ core, P.parent v ∈ core)
    (trunk : Finset core) (hTrunk : (P.restrict core hRoot hClosed).root ∈ trunk)
    {i K : ℕ} (hi : 0 < i) (ambient : Finset V)
    (hTrunkClosed : ∀ v ∈ trunk, 0 < (P.restrict core hRoot hClosed).depth v →
      (P.restrict core hRoot hClosed).parent v ∈ trunk)
    (hDom : ordinaryDepth*(Finset.univ.filter (fun v : core =>
        (P.restrict core hRoot hClosed).layer hTrunk v < i)).card ≤
      (Finset.univ.filter (fun v : core => (P.restrict core hRoot hClosed).layer hTrunk v = i)).card)
    (hSmall : 2*ambient.card ≤ (K+1)*
      (Finset.univ.filter (fun v : core => (P.restrict core hRoot hClosed).layer hTrunk v = i)).card)
    (hAmbient : ∀ v : core, (P.restrict core hRoot hClosed).layer hTrunk v = i →
      P.descendantSet v.val ⊆ ambient) :
    let Q := P.restrict core hRoot hClosed
    let D := trunk.image Subtype.val
    let hD : P.root ∈ D := Finset.mem_image_of_mem Subtype.val hTrunk
    let roots := (Finset.univ.filter (fun v : core => Q.layer hTrunk v = i)).image Subtype.val
    let fixed := (Finset.univ.filter (fun v : core => Q.layer hTrunk v < i)).image Subtype.val
    ∃ retained : Finset V, retained ⊆ roots ∧ roots.card ≤ 2*retained.card ∧
      (∀ v ∈ retained, (P.descendantSet v).card ≤ K ∧ P.parent v ∈ fixed ∧ P.layer hD v = i) ∧
      (retained : Set V).PairwiseDisjoint P.descendantSet ∧
      ordinaryDepth*fixed.card ≤ roots.card ∧
      ∃ blocks : SiblingBlocks retained P.parent 8, roots.card ≤ 400*blocks.blocks.card := by
  classical
  intro Q D hD roots fixed
  have hDclosed (v : V) (hv : v ∈ D) (hp : 0 < P.depth v) : P.parent v ∈ D := by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image_of_mem Subtype.val (hTrunkClosed w hw hp)
  have hRootCard : roots.card = (Finset.univ.filter (fun v : core => Q.layer hTrunk v = i)).card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hFixedCard : fixed.card = (Finset.univ.filter (fun v : core => Q.layer hTrunk v < i)).card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hProper (v : V) (hv : v ∈ roots) : P.layer hD v = i := by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    exact (P.restrict_layer core hRoot hClosed trunk hTrunk w).trans (Finset.mem_filter.mp hw).2
  have hParent (v : V) (hv : v ∈ roots) : P.parent v ∈ fixed := by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    have hLayer := (Finset.mem_filter.mp hw).2
    have hOut : w ∉ trunk := fun hn => (Nat.ne_of_gt hi)
      (hLayer.symm.trans ((Q.layer_zero_iff hTrunk w).mpr hn))
    have hPar := Q.layer_parent hTrunk hOut
    exact Finset.mem_image_of_mem Subtype.val
      (show Q.parent w ∈ Finset.univ.filter (fun u => Q.layer hTrunk u < i) from
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
  have hRegion (v : V) (hv : v ∈ roots) : P.descendantSet v ⊆ ambient := by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    exact hAmbient w (Finset.mem_filter.mp hw).2
  have hDom' : ordinaryDepth*fixed.card ≤ roots.card := by
    rw [hFixedCard,hRootCard]
    exact hDom
  have hSmall' : 2*ambient.card ≤ (K+1)*roots.card := by rw [hRootCard]; exact hSmall
  obtain ⟨retained,hRet,hHalf,hCap,hDis⟩ :=
    P.bounded_layer_branches_in hD hDclosed roots ambient hi hProper hRegion hSmall'
  obtain ⟨blocks⟩ := exists_sibling_blocks retained P.parent (by decide : 0 < 8)
  have hSites : (retained.image P.parent).card ≤ fixed.card :=
    Finset.card_le_card (fun _ h => by
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      exact hParent v (hRet hv))
  have hCount := blocks.count.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 7 hSites) _)
  exact ⟨retained,hRet,hHalf,fun v hv => ⟨hCap v hv,hParent v (hRet hv),hProper v (hRet hv)⟩,
    hDis,hDom',blocks,enough_sibling_places hDom' hHalf hCount⟩

end HarmoniousTrees.Compact.ParentDepth
