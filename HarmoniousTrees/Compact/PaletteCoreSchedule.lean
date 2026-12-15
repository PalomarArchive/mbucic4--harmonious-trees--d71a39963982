module

public import HarmoniousTrees.Compact.PaletteOrdering
public import HarmoniousTrees.Compact.PaletteSchedule

@[expose] public section

/-! The marked vertices and the four-parent groups give an ordered batch schedule. -/

namespace HarmoniousTrees.Compact

open Finset RankedAffine

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem stageVertices_filter_rank (sites : Finset V) (time : V → ℕ) (j : ℕ) :
    stageVertices ∅ (fun i => sites.filter (fun x => time x = i)) j =
      sites.filter (fun x => time x < j) := by
  induction j with
  | zero => simp [stageVertices]
  | succ j ih =>
    rw [stageVertices, ih]
    ext x
    by_cases hx : x ∈ sites <;> simp [hx]; omega

/-- The nongroup marks are scheduled by depth, then each group is exposed
as one batch, then the unmarked vertices are scheduled by depth. -/
theorem exists_palette_core_schedule (T : SimpleGraph V) [DecidableRel T.Adj]
    (parent : V → Option V) (depth : V → ℕ)
    (hOrientation : ∀ u v, T.Adj u v → parent u = some v ∨ parent v = some u)
    (hDepth : ∀ u v, parent u = some v → depth v < depth u)
    (sites marked : Finset V) (hMarked : marked ⊆ sites)
    (hClosed : ∀ v ∉ marked, (markedChildren parent marked v).card ≤ 1)
    {B : ℕ} (group : (Fin B × Fin 4) ↪ marked)
    (hGroupDeg : ∀ s, (T.induce (marked : Set V)).degree (group s) ≤ 8)
    (hGroupInd : ∀ i j, ¬ T.Adj (group i).val (group j).val) :
    ∃ (k : ℕ) (batch : ℕ → Finset V) (slot : ∀ j, batch j ↪ Fin 4) (stage : Fin B ↪ Fin k),
      stageVertices ∅ batch k = sites ∧
      (∀ j, stageVertices ∅ batch j ⊆ sites) ∧
      (∀ j, Disjoint (stageVertices ∅ batch j) (batch j)) ∧
      (∀ j, ∀ u ∈ batch j, ∀ v ∈ batch j, ¬ T.Adj u v) ∧
      (∀ j, Fintype.card (BatchEdges T (stageVertices ∅ batch j) (batch j)) ≤ (batch j).card * 8) ∧
      ∀ (i : Fin B) (s : Fin 4), ∃ h : (group (i, s)).val ∈ batch (stage i).val,
        slot (stage i).val ⟨(group (i, s)).val, h⟩ = s := by
  classical
  let tag := Fintype.equivFin V
  let N := Fintype.card V
  let L := (∑ v, depth v) + 1
  let cut := L * N
  let idx (v : V) := depth v * N + (tag v).val
  let vGroup := group.trans (Function.Embedding.subtype fun x => x ∈ marked)
  let groupSites := (univ : Finset (Fin B × Fin 4)).image vGroup
  have hIdx (v : V) : idx v < cut := by
    have hd : depth v < L := by
      have hs : depth v ≤ ∑ u, depth u := single_le_sum (fun u _ => Nat.zero_le (depth u)) (mem_univ v)
      dsimp [L]
      omega
    have ht : (tag v).val < N := (tag v).isLt
    calc
      idx v < (depth v + 1) * N := by simp only [idx, Nat.add_mul, one_mul]; omega
      _ ≤ cut := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hd)
  have hIdxDepth {u v : V} (h : idx u ≤ idx v) : depth u ≤ depth v := by
    by_contra! hd
    have ht : (tag v).val < N := (tag v).isLt
    have huv : (depth v + 1) * N ≤ depth u * N := Nat.mul_le_mul_right _ hd
    simp only [Nat.add_mul, one_mul] at huv
    dsimp [idx] at h
    omega
  have hIdxInj : Function.Injective idx := by
    intro u v h
    have hd := le_antisymm (hIdxDepth h.le) (hIdxDepth h.ge)
    apply tag.injective
    apply Fin.ext
    dsimp [idx] at h
    rw [hd] at h
    omega
  have hGroupSite (i : Fin B) (s : Fin 4) : vGroup (i, s) ∈ groupSites :=
    mem_image.mpr ⟨(i, s), mem_univ _, rfl⟩
  let time (v : V) : ℕ :=
    if h : v ∈ groupSites then cut + (mem_image.mp h).choose.1.val
    else if v ∈ marked then idx v else cut + B + idx v
  have hTimeGroup (i : Fin B) (s : Fin 4) : time (vGroup (i, s)) = cut + i.val := by
    simp only [time, dite_eq_left (hGroupSite i s)]
    have he := vGroup.injective (mem_image.mp (hGroupSite i s)).choose_spec.2
    rw [he]
  have hTimeMark {v : V} (hv : v ∈ marked) (hg : v ∉ groupSites) : time v = idx v := by
    simp only [time, dite_eq_right hg, ite_eq_left hv]
  have hTimeOther {v : V} (hv : v ∉ marked) : time v = cut + B + idx v := by
    have hg : v ∉ groupSites := by
      intro h
      obtain ⟨q, _, rfl⟩ := mem_image.mp h
      exact hv (group q).property
    simp only [time, dite_eq_right hg, ite_eq_right hv]
  let k := cut + B + cut
  let stage : Fin B ↪ Fin k :=
    ⟨fun i => ⟨cut + i.val, by have := i.isLt; dsimp [k]; omega⟩,
      fun _ _ h => Fin.ext (by simpa only [Nat.add_left_cancel_iff] using congrArg Fin.val h)⟩
  let batch (j : ℕ) := sites.filter (fun x => time x = j)
  let old (j : ℕ) := stageVertices ∅ batch j
  have hOld (j : ℕ) : old j = sites.filter (fun x => time x < j) := stageVertices_filter_rank _ _ _
  have hAtGroup (i : Fin B) : batch (stage i).val = (univ : Finset (Fin 4)).image (fun s => vGroup (i, s)) := by
    ext v
    constructor
    · intro hv
      have ht : time v = cut + i.val := (mem_filter.mp hv).2
      by_cases hg : v ∈ groupSites
      · obtain ⟨⟨j, s⟩, _, rfl⟩ := mem_image.mp hg
        have he : j = i := Fin.ext (by rw [hTimeGroup] at ht; omega)
        subst j
        exact mem_image.mpr ⟨s, mem_univ _, rfl⟩
      · have hi := i.isLt
        have hb := hIdx v
        by_cases hm : v ∈ marked
        · rw [hTimeMark hm hg] at ht
          omega
        · rw [hTimeOther hm] at ht
          omega
    · intro hv
      obtain ⟨s, _, rfl⟩ := mem_image.mp hv
      exact mem_filter.mpr ⟨hMarked (group (i, s)).property, hTimeGroup i s⟩
  have hRange {j : ℕ} (h : cut ≤ j ∧ j < cut + B) : ∃ i : Fin B, (stage i).val = j :=
    ⟨⟨j - cut, by omega⟩, by change cut + (j - cut) = j; omega⟩
  have hOrd {j : ℕ} (hj : ¬ (cut ≤ j ∧ j < cut + B)) {v : V} (hv : v ∈ batch j) :
      (j < cut ∧ v ∈ marked ∧ time v = idx v) ∨
        (cut + B ≤ j ∧ v ∉ marked ∧ time v = cut + B + idx v) := by
    have ht : time v = j := (mem_filter.mp hv).2
    have hb := hIdx v
    by_cases hg : v ∈ groupSites
    · obtain ⟨⟨i, s⟩, _, rfl⟩ := mem_image.mp hg
      rw [hTimeGroup] at ht
      have hi := i.isLt
      omega
    · by_cases hm : v ∈ marked
      · have he := hTimeMark hm hg
        exact Or.inl ⟨by omega, hm, he⟩
      · have he := hTimeOther hm
        exact Or.inr ⟨by omega, hm, he⟩
  have hOrdUnique {j : ℕ} (hj : ¬ (cut ≤ j ∧ j < cut + B)) {u v : V}
      (hu : u ∈ batch j) (hv : v ∈ batch j) : u = v := by
    have htu : time u = j := (mem_filter.mp hu).2
    have htv : time v = j := (mem_filter.mp hv).2
    apply hIdxInj
    rcases hOrd hj hu with ⟨hl, _, h₁⟩ | ⟨hr, _, h₁⟩ <;>
      rcases hOrd hj hv with ⟨hl', _, h₂⟩ | ⟨hr', _, h₂⟩ <;> omega
  have hCount (j : ℕ) : (batch j).card ≤ 4 := by
    by_cases hj : cut ≤ j ∧ j < cut + B
    · obtain ⟨i, rfl⟩ := hRange hj
      rw [hAtGroup i]
      exact card_image_le.trans (by simp)
    · exact (card_le_one.mpr (fun _ hu _ hv => hOrdUnique hj hu hv)).trans (by decide)
  let groupIndex (j : ℕ) (h : cut ≤ j ∧ j < cut + B) : Fin B := ⟨j - cut, by omega⟩
  have hStage (j : ℕ) (h : cut ≤ j ∧ j < cut + B) : (stage (groupIndex j h)).val = j := by
    change cut + (j - cut) = j
    omega
  have hGroupBatch (j : ℕ) (h : cut ≤ j ∧ j < cut + B) (u : batch j) :
      ∃ s : Fin 4, vGroup (groupIndex j h, s) = u.val := by
    have he : batch j = (univ : Finset (Fin 4)).image (fun s => vGroup (groupIndex j h, s)) :=
      (congrArg batch (hStage j h)).symm.trans (hAtGroup _)
    have hMem : u.val ∈ (univ : Finset (Fin 4)).image (fun s => vGroup (groupIndex j h, s)) := he ▸ u.property
    obtain ⟨s, _, hs⟩ := mem_image.mp hMem
    exact ⟨s, hs⟩
  let slot (j : ℕ) : batch j ↪ Fin 4 :=
    if h : cut ≤ j ∧ j < cut + B then
      ⟨fun v => (hGroupBatch j h v).choose,
        fun u v hEq => Subtype.ext ((hGroupBatch j h u).choose_spec.symm.trans
          ((congrArg (fun s => vGroup (groupIndex j h, s)) hEq).trans (hGroupBatch j h v).choose_spec))⟩
    else ((Fintype.equivFin (batch j)).toEmbedding.trans (Fin.castLEEmb (by
      rw [Fintype.card_coe]; exact hCount j)))
  refine ⟨k, batch, slot, stage, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change old k = sites
    rw [hOld k]
    ext v
    simp only [mem_filter, and_iff_left_iff_imp]
    intro _
    have hb := hIdx v
    by_cases hg : v ∈ groupSites
    · obtain ⟨⟨i, s⟩, _, rfl⟩ := mem_image.mp hg
      rw [hTimeGroup]
      have hi := i.isLt
      dsimp [k]
      omega
    · by_cases hm : v ∈ marked
      · rw [hTimeMark hm hg]
        dsimp [k]
        omega
      · rw [hTimeOther hm]
        dsimp [k]
        omega
  · intro j
    change old j ⊆ sites
    rw [hOld j]
    exact filter_subset _ _
  · intro j
    change Disjoint (old j) (batch j)
    rw [disjoint_left, hOld j]
    intro v hv hw
    exact (ne_of_lt (mem_filter.mp hv).2) (mem_filter.mp hw).2
  · intro j u hu v hv
    by_cases hj : cut ≤ j ∧ j < cut + B
    · obtain ⟨i, rfl⟩ := hRange hj
      rw [hAtGroup i] at hu hv
      obtain ⟨s, _, rfl⟩ := mem_image.mp hu
      obtain ⟨t, _, rfl⟩ := mem_image.mp hv
      exact hGroupInd (i, s) (i, t)
    · rw [← hOrdUnique hj hu hv]
      exact T.loopless.irrefl u
  · intro j
    apply card_batchEdges_le T (old j) (batch j) (L := 8)
    intro u
    have hMarkedOld (h : j ≤ cut + B) : old j ⊆ marked := by
      intro v hv
      by_contra hn
      rw [hOld] at hv
      have ht := (mem_filter.mp hv).2
      rw [hTimeOther hn] at ht
      omega
    have hDegree {v : V} (hv : v ∈ marked) (h : old j ⊆ marked) :
          Fintype.card {x : old j // T.Adj v x.val} ≤ (T.induce (marked : Set V)).degree ⟨v, hv⟩ := by
        rw [← SimpleGraph.card_neighborSet_eq_degree]
        exact Fintype.card_le_of_injective
          (fun x => (⟨⟨x.val.val, h x.val.property⟩, x.property⟩ :
            (T.induce (marked : Set V)).neighborSet ⟨v, hv⟩))
          (fun x y he => Subtype.ext (Subtype.ext (congrArg (fun z => z.val.val) he)))
    by_cases hj : cut ≤ j ∧ j < cut + B
    · let i := groupIndex j hj
      obtain ⟨s, hs⟩ := hGroupBatch j hj u
      have hm : u.val ∈ marked := by rw [← hs]; exact (group (i, s)).property
      exact (hDegree hm (hMarkedOld hj.2.le)).trans (by
        have he : (⟨u.val, hm⟩ : marked) = group (i, s) := Subtype.ext hs.symm
        rw [he]; exact hGroupDeg (i, s))
    · rcases hOrd hj u.property with ⟨hEarly, hm, hu⟩ | ⟨_, hm, hu⟩
      · have hEarlier (x : V) (hx : x ∈ old j) (ha : T.Adj u.val x) :
            parent u.val = some x := by
          have ht := (mem_filter.mp (hOld j ▸ hx)).2
          have huj : time u.val = j := (mem_filter.mp u.property).2
          have hg : x ∉ groupSites := by
            intro hg
            obtain ⟨⟨i, s⟩, _, rfl⟩ := mem_image.mp hg
            rw [hTimeGroup] at ht
            omega
          rw [hTimeMark (hMarkedOld (by omega) hx) hg] at ht
          have hdx : depth x ≤ depth u.val := hIdxDepth (by omega)
          exact (hOrientation _ _ ha).resolve_right (fun hc => (not_lt_of_ge hdx) (hDepth _ _ hc))
        have hOne (x y : {x : old j // T.Adj u.val x.val}) : x = y := by
          apply Subtype.ext
          apply Subtype.ext
          exact Option.some.inj ((hEarlier _ x.val.property x.property).symm.trans
            (hEarlier _ y.val.property y.property))
        have hSub : Subsingleton {x : old j // T.Adj u.val x.val} := ⟨hOne⟩
        exact (Fintype.card_le_one_iff_subsingleton.mpr hSub).trans (by decide)
      · have hEarlier (x : V) (hx : x ∈ old j) (hn : x ∉ marked) : depth x ≤ depth u.val := by
          have ht := (mem_filter.mp (hOld j ▸ hx)).2
          have huj : time u.val = j := (mem_filter.mp u.property).2
          rw [hTimeOther hn] at ht
          exact hIdxDepth (by omega)
        let e : {x : old j // T.Adj u.val x.val} ≃ (old j).filter (T.Adj u.val) :=
          { toFun := fun x => ⟨x.val.val, mem_filter.mpr ⟨x.val.property, x.property⟩⟩
            invFun := fun x => ⟨⟨x.val, (mem_filter.mp x.property).1⟩, (mem_filter.mp x.property).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr e, Fintype.card_coe]
        exact (earlierNeighbours_le_marked_children T parent depth hOrientation hDepth marked (old j)
          u.val hEarlier).trans (by have := hClosed _ hm; omega)
  · intro i s
    have hMem : (group (i, s)).val ∈ batch (stage i).val := by
      rw [hAtGroup]
      exact mem_image.mpr ⟨s, mem_univ _, rfl⟩
    refine ⟨hMem, ?_⟩
    have hi := i.isLt
    have hj : cut ≤ (stage i).val ∧ (stage i).val < cut + B := by change cut ≤ cut + i.val ∧ cut + i.val < cut + B; omega
    simp only [slot, dite_eq_left hj]
    let v : batch (stage i).val := ⟨(group (i, s)).val, hMem⟩
    let chosen := (hGroupBatch (stage i).val hj v).choose
    change chosen = s
    have hI : groupIndex (stage i).val hj = i := stage.injective (Fin.ext (hStage (stage i).val hj))
    have hChosen : vGroup (groupIndex (stage i).val hj, chosen) = vGroup (i, s) :=
      (hGroupBatch (stage i).val hj v).choose_spec
    exact congrArg Prod.snd (vGroup.injective (by simpa only [hI] using hChosen))

end HarmoniousTrees.Compact
