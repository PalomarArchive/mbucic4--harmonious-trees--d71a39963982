module

public import HarmoniousTrees.Compact.TerminalLeaves
public import HarmoniousTrees.BoundedResidualInput

@[expose] public section

/-! Join the routed core to the terminal nonhub leaf stage on the original
tree, while keeping the untouched direct hub leaves outside the integer graph. -/

namespace HarmoniousTrees.Compact

variable {V : Type*} {G : SimpleGraph V}

theorem residual_leaf_keys {excluded used : Set V} (leaves : List V) (hNo : leaves.Nodup)
    (hMem : ∀ w, w ∈ leaves ↔ w ∉ excluded ∧ w ∉ used) :
    ∃ keys : List (residualLeaves excluded used), keys.Nodup ∧ (∀ v, v ∈ keys) ∧ keys.map (fun v => v.val.val) = leaves := by
  let into (x : {v : V // v ∈ leaves}) : residualLeaves excluded used :=
    ⟨⟨x.val, ((hMem x.val).mp x.property).1⟩, ((hMem x.val).mp x.property).2⟩
  have hInj : Function.Injective into := fun x y h => Subtype.ext (congrArg (fun v => v.val.val) h)
  refine ⟨leaves.attach.map into, (List.nodup_attach.mpr hNo).map hInj, ?_, ?_⟩
  · intro w
    let v : {v : V // v ∈ leaves} := ⟨w.val.val, (hMem _).mpr ⟨w.val.property, w.property⟩⟩
    exact List.mem_map.mpr ⟨v, List.mem_attach leaves v, Subtype.ext (Subtype.ext rfl)⟩
  · simpa only [List.map_map, Function.comp_def, into] using List.attach_map_subtype_val leaves

theorem reservoir_terminal_site_count (G : SimpleGraph V) [Finite V] {excluded used : Set V} (hUsed : used ⊆ excludedᶜ)
    (old : used → ℤ) (hInj : Function.Injective old)
    (keys : List (residualLeaves excluded used)) (hKeys : keys.Nodup) (hCover : ∀ v, v ∈ keys) :
    (Set.range old).ncard + keys.length = Nat.card (excludedᶜ : Set V) := by
  classical
  let pending := residualLeaves excluded used
  letI : Fintype pending := Fintype.ofFinite pending
  have hKeysFin : keys.toFinset = (Finset.univ : Finset pending) :=
    Finset.eq_univ_of_forall fun v => List.mem_toFinset.mpr (hCover v)
  have hPending : Nat.card pending = keys.length := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← hKeysFin, List.toFinset_card_of_nodup hKeys]
  have hOld : Nat.card used = (Set.range old).ncard := Nat.card_congr (Equiv.ofInjective old hInj)
  have hComp : Nat.card (pendingᶜ : Set (excludedᶜ : Set V)) = Nat.card used :=
    Nat.card_congr (residualComplementIso G hUsed).toEquiv
  have hCount := Set.ncard_compl_add_ncard pending
  change Nat.card (pendingᶜ : Set (excludedᶜ : Set V)) + Nat.card pending = Nat.card (excludedᶜ : Set V) at hCount
  rwa [hComp, hOld, hPending] at hCount

theorem residual_parents_in_core [Finite V] (hG : G.Connected) {g : V} (hg : g ∈ skeletonVertices G)
    {excluded used : Set V} (hCore : skeletonVertices G ⊆ used) (hUsed : used ⊆ excludedᶜ) :
    ∃ parent : residualLeaves excluded used → ((residualLeaves excluded used)ᶜ : Set (excludedᶜ : Set V)),
      ∀ w, (parent w).val.val ∈ skeletonVertices G ∧
        IsLeafAt G w.val.val (parent w).val.val ∧
        IsLeafAt (G.induce excludedᶜ) w.val (parent w).val := by
  classical
  have hOwner (w : residualLeaves excluded used) : ∃ p ∈ skeletonVertices G, IsLeafAt G w.val.val p :=
    outside_skeleton_leaf_at_skeleton hG hg (fun hw => w.property (hCore hw))
  choose owner hIn hLeaf using hOwner
  let parent (w : residualLeaves excluded used) : ((residualLeaves excluded used)ᶜ : Set (excludedᶜ : Set V)) :=
    ⟨⟨owner w, hUsed (hCore (hIn w))⟩, not_not.mpr (hCore (hIn w))⟩
  exact ⟨parent, fun w => ⟨hIn w, hLeaf w, (hLeaf w).1, fun u h => Subtype.ext ((hLeaf w).2 u.val h)⟩⟩

theorem finish_reservoir_nonhub_leaves [Finite V] {excluded used : Set V} (hUsed : used ⊆ excludedᶜ)
    (parent : residualLeaves excluded used → ((residualLeaves excluded used)ᶜ : Set (excludedᶜ : Set V)))
    (hLeaf : ∀ w, IsLeafAt (G.induce excludedᶜ) w.val (parent w).val)
    (old : used → ℤ) (hInj : Function.Injective old) (hDistinct : HasDistinctEdgeSums (G.induce used) old)
    (top upper origin maximum : ℤ) (slots : ℕ) (positive pairs : List ℤ)
    (hTop : top ∈ Set.range old) (hBound : ∀ v, old v ∈ Set.Icc top upper)
    (hBalance : Set.range (fun e : (G.induce used).edgeSet => edgeSum old e.val) = Set.range old \ {top})
    (keys : List (residualLeaves excluded used)) (hKeys : keys.Nodup) (hCover : ∀ v, v ∈ keys)
    (hShifts : (keys.map (old ∘ residualComplementIso G hUsed ∘ parent)).Perm
      (positive ++ (pairs.map (fun a => [a, -a])).flatten))
    (hOrigin : top < origin) (hPositive : ∀ a ∈ positive, 0 < a)
    (hPairs : ∀ a ∈ pairs, 0 < a ∧ a ≤ maximum)
    (hRoom : 2 * ((Set.range old).ncard + positive.length + 2 * pairs.length) < slots + 1) :
    ∃ label : (excludedᶜ : Set V) → ℤ,
      Function.Injective label ∧ HasDistinctEdgeSums (G.induce excludedᶜ) label ∧
      (∀ v : used, label ⟨v.val, hUsed v.property⟩ = old v) ∧
      (∀ v, label v ∈ Set.Icc (top - positive.sum) (max upper (origin + slots + maximum))) ∧
      Set.range (fun e : (G.induce excludedᶜ).edgeSet => edgeSum label e.val) = Set.range label \ {top - positive.sum} := by
  classical
  let pending := residualLeaves excluded used
  let e := residualComplementIso G hUsed
  let values := old ∘ e
  let H := G.induce excludedᶜ
  have hRange : Set.range values = Set.range old := e.surjective.range_comp _
  have hColours : Set.range (fun a : (H.induce pendingᶜ).edgeSet => edgeSum values a.val) =
      Set.range (fun a : (G.induce used).edgeSet => edgeSum old a.val) := by
    have hComp (a : (H.induce pendingᶜ).edgeSet) : edgeSum values a.val = edgeSum old (e.mapEdgeSet a).val :=
      edgeSum_comp e old a.val
    rw [show (fun a : (H.induce pendingᶜ).edgeSet => edgeSum values a.val) =
      (fun a : (G.induce used).edgeSet => edgeSum old a.val) ∘ e.mapEdgeSet from funext hComp]
    exact e.mapEdgeSet.surjective.range_comp _
  have h' : Set.range values = insert top (Set.range (fun a : (H.induce pendingᶜ).edgeSet => edgeSum values a.val)) := by
    rw [hRange, hColours, hBalance]
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
    by_cases he : x = top
    · exact iff_of_true (he.symm ▸ hTop) (Or.inl he)
    · simp [he]
  have hMissing : top ∉ Set.range (fun a : (H.induce pendingᶜ).edgeSet => edgeSum values a.val) := by
    rw [hColours, hBalance]
    simp
  obtain ⟨label, hFullInj, hFullDistinct, hKeep, hFullBound, hFullBalance⟩ :=
    finish_terminal_leaves pending parent hLeaf values (hInj.comp e.injective) (hDistinct.comp_iso e)
      keys hKeys hCover top upper origin maximum slots positive pairs hOrigin hPositive hPairs
      (fun v => hBound (e v)) h' hMissing hShifts (by rw [hRange]; exact hRoom)
  refine ⟨label, hFullInj, hFullDistinct, fun v => ?_, hFullBound, hFullBalance⟩
  have hKeep' := hKeep (e.symm v)
  simp only [values, Function.comp_apply, e.apply_symm_apply] at hKeep'
  exact hKeep'

theorem finish_reservoir_nonhub_leaves_linear [Finite V] {excluded used : Set V} (hUsed : used ⊆ excludedᶜ)
    (parent : residualLeaves excluded used → ((residualLeaves excluded used)ᶜ : Set (excludedᶜ : Set V)))
    (hLeaf : ∀ w, IsLeafAt (G.induce excludedᶜ) w.val (parent w).val)
    (old : used → ℤ) (hInj : Function.Injective old) (hDistinct : HasDistinctEdgeSums (G.induce used) old)
    (top upper maximum : ℤ) (positive pairs : List ℤ) (hTop : top ∈ Set.range old)
    (hBound : ∀ v, old v ∈ Set.Icc top upper)
    (hBalance : Set.range (fun e : (G.induce used).edgeSet => edgeSum old e.val) = Set.range old \ {top})
    (keys : List (residualLeaves excluded used)) (hKeys : keys.Nodup) (hCover : ∀ v, v ∈ keys)
    (hShifts : (keys.map (old ∘ residualComplementIso G hUsed ∘ parent)).Perm
      (positive ++ (pairs.map (fun a => [a, -a])).flatten))
    (hTopNonpos : top ≤ 0) (hPositive : ∀ a ∈ positive, 0 < a) (hPairs : ∀ a ∈ pairs, 0 < a ∧ a ≤ maximum) :
    let hi := max upper (1 + 2 * ((Set.range old).ncard + keys.length) + maximum)
    ∃ label : (excludedᶜ : Set V) → ℤ, Function.Injective label ∧ HasDistinctEdgeSums (G.induce excludedᶜ) label ∧
      (∀ v : used, label ⟨v.val, hUsed v.property⟩ = old v) ∧
      (∀ v, label v ∈ Set.Icc (top - positive.sum) hi) ∧
      Set.range (fun e : (G.induce excludedᶜ).edgeSet => edgeSum label e.val) = Set.range label \ {top - positive.sum} := by
  intro hi
  have hCycleLength (ps : List ℤ) : (ps.map (fun a => [a, -a])).flatten.length = 2 * ps.length := by
    induction ps with
    | nil => rfl
    | cons a ps ih => simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, List.length_nil, ih]; omega
  have hLen := hShifts.length_eq
  simp only [List.length_map, List.length_append, hCycleLength] at hLen
  let slots := 2 * ((Set.range old).ncard + keys.length)
  have hRoom : 2 * ((Set.range old).ncard + positive.length + 2 * pairs.length) < slots + 1 := by dsimp [slots]; omega
  simpa only [hi, slots, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using
    finish_reservoir_nonhub_leaves hUsed parent hLeaf old hInj hDistinct top upper 1 maximum slots positive pairs
      hTop hBound hBalance keys hKeys hCover hShifts (by omega) hPositive hPairs hRoom

end HarmoniousTrees.Compact
