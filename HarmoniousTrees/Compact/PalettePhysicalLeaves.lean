module

public import HarmoniousTrees.Compact.PaletteActiveLeaves

@[expose] public section

/-! Separate inactive leaves for the exposure schedule and identify the remaining physical fibres. -/

namespace HarmoniousTrees.Compact

open Finset ActiveMass

variable {n : ℕ}

noncomputable def palettePrelabelSites (T : SimpleGraph (Fin n)) (w : ℝ) : Finset (Fin n) :=
  univ \ palettePending T w

theorem palette_nonleaves_prelabel (T : SimpleGraph (Fin n)) (w : ℝ) :
    nonleaves T ⊆ palettePrelabelSites T w := by
  intro v hv
  refine mem_sdiff.mpr ⟨mem_univ _,fun h => ?_⟩
  obtain ⟨p,_,hp⟩ := mem_biUnion.mp h
  exact (mem_sdiff.mp hv).2 ((mem_leafVertices T v).mpr ⟨p,(mem_leafSet T).mp hp⟩)

theorem exists_palette_inactive_list (T : SimpleGraph (Fin n)) (hT : T.Connected)
    (hn : 3 ≤ n) (w : ℝ) :
    ∃ (leaves : List (Fin n)) (root : Fin n → Fin n), leaves.Nodup ∧
      (∀ v ∈ leaves, v ∉ nonleaves T) ∧
      (∀ v ∈ leaves, IsLeafAt T v (root v) ∧ root v ∈ nonleaves T) ∧
      nonleaves T ∪ leaves.toFinset = palettePrelabelSites T w ∧
      leaves.length ≤ (palettePrelabelSites T w).card := by
  classical
  let s := palettePrelabelSites T w \ nonleaves T
  have hEach (v : Fin n) : ∃ p, v ∈ s → IsLeafAt T v p ∧ p ∈ nonleaves T := by
    by_cases hv : v ∈ s
    · have hm : v ∈ leafVertices T := by
        by_contra h
        exact (mem_sdiff.mp hv).2 (mem_sdiff.mpr ⟨mem_univ _,h⟩)
      obtain ⟨p,hp⟩ := (mem_leafVertices T v).mp hm
      have hCount : 0 < leafNeighbourCount T p := by
        rw [← card_leafSet]
        exact card_pos.mpr ⟨v,(mem_leafSet T).mpr hp⟩
      exact ⟨p, fun _ => ⟨hp,parents_subset_nonleaves T hT hn (mem_filter.mpr ⟨mem_univ _,hCount⟩)⟩⟩
    · exact ⟨v,fun h => (hv h).elim⟩
  choose root hRoot using hEach
  refine ⟨s.toList,root,nodup_toList _,fun _ hv => (mem_sdiff.mp (mem_toList.mp hv)).2,
    fun v hv => hRoot v (mem_toList.mp hv),?_,?_⟩
  · rw [toList_toFinset]
    ext v
    simp only [s,mem_union,mem_sdiff]
    exact ⟨fun h => h.elim (fun hv => palette_nonleaves_prelabel T w hv) And.left,
      fun h => or_iff_not_imp_left.mpr (fun hn => ⟨h,hn⟩)⟩
  · rw [length_toList]
    exact card_le_card sdiff_subset

theorem exists_palette_physical_types (T : SimpleGraph (Fin n)) (hT : T.Connected)
    (hn : 3 ≤ n) {w : ℝ} (hw : 0 < w) :
    let sites := palettePrelabelSites T w
    ∃ type : {v : Fin n // v ∉ sites} → paletteParents T w,
      (∀ v, IsLeafAt T v.val (type v).val) ∧
      (∀ v, (type v).val ∈ sites) ∧
      ∀ p, Nat.card {v // type v = p} = leafNeighbourCount T p.val := by
  classical
  intro sites
  obtain ⟨p,hp,hOld,hCount⟩ := exists_palette_pending_parent T hT hn hw
  let e : {v : Fin n // v ∉ sites} ≃ palettePending T w :=
    Equiv.subtypeEquivRight (fun v => by simp [sites,palettePrelabelSites])
  refine ⟨p ∘ e,fun v => hp (e v),fun v => palette_nonleaves_prelabel T w (hOld (e v)),fun i => ?_⟩
  let eqv : {v // (p ∘ e) v = i} ≃ {v // p v = i} :=
    ⟨fun v => ⟨e v.val,v.property⟩, fun v => ⟨e.symm v.val,by simp [v.property]⟩,
      fun v => Subtype.ext (e.symm_apply_apply _),fun v => Subtype.ext (e.apply_symm_apply _)⟩
  exact (Nat.card_congr eqv).trans (hCount i)

end HarmoniousTrees.Compact
