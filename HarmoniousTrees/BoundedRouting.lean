module

public import HarmoniousTrees.BoundedSkeletonLeaves
public import HarmoniousTrees.BoundedResidualInput
public import HarmoniousTrees.ResidualLeafRoutes

@[expose] public section

/-! The bounded-skeleton construction with two auxiliary leaf-rich vertices and a final hub. -/

namespace HarmoniousTrees

open BoundedSkeletonResidues IntegerRayRouting

/-- A finite form of the bounded-routing lemma with explicit quota and modulus requirements. -/
theorem rainbow_of_bounded_skeleton_routing {V : Type} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hTree : G.IsTree) (g u v : skeletonVertices G) (hgu : g ≠ u) (hgv : g ≠ v) (huv : u ≠ v)
    (hCard : Nat.card (skeletonVertices G) = k + 3)
    (hCountU : (8 * modA k + modA k * modB k + 1).toNat ≤ (leafNeighbours G u.val).ncard)
    (hCountV : 2 * (8 * modA k + modA k * modB k + 1).toNat + 1 ≤ (leafNeighbours G v.val).ncard)
    (hUV : (leafNeighbours G u.val).ncard ≤ (leafNeighbours G v.val).ncard)
    (hWidth : 8 * modA k + modA k * modB k + 1 + modA k +
      (3 * modB k + 1) * (Nat.card ((leafNeighbours G g.val)ᶜ : Set V) : ℤ) ≤ (Nat.card V : ℤ)) :
    ∃ label : V → ZMod (Nat.card V), IsRainbowBijection G label := by
  classical
  let : Nonempty V := ⟨g.val⟩
  let : NeZero (Nat.card V) := ⟨Nat.ne_of_gt Nat.card_pos⟩
  let K := (8 * modA k + modA k * modB k + 1).toNat
  have hVK : K ≤ (leafNeighbours G v.val).ncard := by
    change 2 * K + 1 ≤ (leafNeighbours G v.val).ncard at hCountV
    omega
  obtain ⟨e, heG, heU, heV, R, chosen, hChosen, ⟨answer⟩⟩ :=
    exists_skeleton_routed_labels hTree g u v hgu hgv huv hCard hCountU hVK
  let A := modA k
  let B := modB k
  let origin := 8 * A + A * B + 1
  let coded := (G.induce (skeletonVertices G)).map e
  let endpoint := gap coded
  have hA : 0 < A := (show (0 : ℤ) < 1 by norm_num).trans (modA_gt_one k)
  have hB : 0 < B := modB_pos k
  have hAB : 2 * A < B := by
    unfold B modB A
    have := modA_gt_one k
    omega
  have hStart : endpoint ≤ 0 := (gap_interval coded).2
  have hOrigin : endpoint < origin := by
    have hProd : 0 ≤ A * B := mul_nonneg hA.le hB.le
    dsimp [origin]
    omega
  let used := skeletonVertices G ∪ Set.range chosen
  let excluded := leafNeighbours G g.val
  have hgu' : g.val ≠ u.val := fun he => hgu (Subtype.ext he)
  have hgv' : g.val ≠ v.val := fun he => hgv (Subtype.ext he)
  have huv' : u.val ≠ v.val := fun he => huv (Subtype.ext he)
  have hUsed : used ⊆ excludedᶜ := routed_vertices_avoid_hub_leaves hgu' hgv' hChosen
  have hBounds : ∀ w, answer.label w ∈ Set.Ico (-A) origin := routed_skeleton_interval e answer
  obtain ⟨values, hValuesInj, hValuesColours, hNoEndpoint, hValuesSet, hValuesBounds, hAgree⟩ :=
    answer.residual_input hUsed hBounds
  let pending := residualLeaves excluded used
  obtain ⟨parent, hParent⟩ := exists_residual_leaf_parent hTree.connected g.property
    (show skeletonVertices G ⊆ used from Set.subset_union_left) hUsed
  have hUValue (w) (hw : w.val.val = u.val) : values w = -A := by
    have hCore : w.val.val ∈ skeletonVertices G := hw.symm ▸ u.property
    have hId : (⟨w.val.val, hCore⟩ : skeletonVertices G) = u := Subtype.ext hw
    rw [hAgree w hCore]
    change Vertex.label k (e ⟨w.val.val, hCore⟩) = -A
    rw [hId, heU]
    rfl
  have hVValue (w) (hw : w.val.val = v.val) : values w = B := by
    have hCore : w.val.val ∈ skeletonVertices G := hw.symm ▸ v.property
    have hId : (⟨w.val.val, hCore⟩ : skeletonVertices G) = v := Subtype.ext hw
    rw [hAgree w hCore]
    change Vertex.label k (e ⟨w.val.val, hCore⟩) = B
    rw [hId, heV]
    rfl
  have hParentValue (w : pending) :
      values (parent w) = Vertex.label k (e ⟨(parent w).val.val, (hParent w).1⟩) :=
    hAgree (parent w) (hParent w).1
  have hOther (w : pending) (hu : (parent w).val.val ≠ u.val) (_ : (parent w).val.val ≠ v.val) :
      0 ≤ values (parent w) := by
    rw [hParentValue]
    apply vertex_label_nonneg_of_ne_u
    intro h
    exact hu (congrArg Subtype.val (e.injective (h.trans heU.symm)))
  have hChosenLarge : R.arrows.length ≤ K := by
    simpa [K] using R.arrows_length_le hA hB
  obtain ⟨keys, hKeys, hCover, hLength, hTotal⟩ := exists_residual_shift_keys hgv' huv' chosen
    hChosenLarge hA hAB hUV hCountV (show pending = _ from rfl) parent
    (fun w => (hParent w).2.1) values hUValue hVValue hOther
  have hgKept : g.val ∈ excludedᶜ := hUsed (Or.inl g.property)
  let hub : (excludedᶜ : Set V) := ⟨g.val, hgKept⟩
  have hgReady : hub ∉ pending := fun h => h (Or.inl g.property)
  have hZero : values ⟨hub, hgReady⟩ = 0 := by
    rw [hAgree _ g.property]
    change Vertex.label k (e g) = 0
    rw [heG]
    rfl
  have hShift (w : pending) : |values (parent w)| ≤ B := by
    rw [hParentValue]
    exact vertex_label_abs_le k _
  have hPositive (w : pending) (hw : 0 < values (parent w)) : A < values (parent w) := by
    rw [hParentValue] at hw ⊢
    exact vertex_label_gt_A_of_pos hw
  have hWidth' : origin + A + (3 * B + 1) * (keys.length : ℤ) ≤ (Nat.card V : ℤ) := by
    have hLen : (keys.length : ℤ) ≤ (Nat.card (excludedᶜ : Set V) : ℤ) := by exact_mod_cast hLength
    have hCoef : 0 ≤ 3 * B + 1 := by omega
    have hMult := mul_le_mul_of_nonneg_left hLen hCoef
    have hOldWidth : origin + A + (3 * B + 1) * (Nat.card (excludedᶜ : Set V) : ℤ) ≤ (Nat.card V : ℤ) := hWidth
    omega
  exact rainbow_after_residual_leaf_routes rfl excluded hub (fun w => w.property) pending parent
    (fun w => (hParent w).2.2) hgReady values hZero hValuesInj hValuesColours keys hKeys hCover
    endpoint A B origin hA.le hStart hOrigin hValuesBounds hNoEndpoint hValuesSet hTotal hShift hPositive hWidth'

end HarmoniousTrees
