module

public import HarmoniousTrees.Compact.SavedTail
public import HarmoniousTrees.Compact.ForestCut

@[expose] public section

/-! Order the bounded set of remaining vertices by ancestry. -/

namespace HarmoniousTrees.Compact.ParentDepth

variable {V : Type*} [DecidableEq V] (D : ParentDepth V)

theorem tail_order (remaining : Finset V) (assigned : List V)
    (hRoot : D.root ∉ remaining)
    (hParent : ∀ v ∈ remaining, D.parent v ∈ assigned ∨ D.parent v ∈ remaining) :
    ∃ order : List V, order.Nodup ∧ order.toFinset = remaining ∧
      PartialRows.ParentsReady D.parent assigned order := by
  induction remaining using Finset.strongInductionOn generalizing assigned with
  | _ remaining ih =>
    by_cases h : remaining.Nonempty
    · obtain ⟨v,hv,hMin⟩ := Finset.exists_min_image remaining D.depth h
      have hPos : 0 < D.depth v := Nat.pos_of_ne_zero (fun he => hRoot (D.eq_root _ he ▸ hv))
      have hp := D.parent_depth v hPos
      have hV : D.parent v ∈ assigned := (hParent v hv).resolve_right (fun he => by
        have := hMin _ he
        omega)
      have hStep (w) (hw : w ∈ remaining.erase v) :
          D.parent w ∈ v :: assigned ∨ D.parent w ∈ remaining.erase v := by
        rcases hParent w (Finset.mem_of_mem_erase hw) with h'|h'
        · exact Or.inl (List.mem_cons_of_mem _ h')
        · by_cases he : D.parent w = v
          · exact Or.inl (List.mem_cons.mpr (.inl he))
          · exact Or.inr (Finset.mem_erase.mpr ⟨he,h'⟩)
      obtain ⟨l,hn,he,hReady⟩ := ih (remaining.erase v) (Finset.erase_ssubset hv)
        (v :: assigned) (fun hu => hRoot (Finset.mem_of_mem_erase hu)) hStep
      refine ⟨v::l,List.nodup_cons.mpr ⟨?_,hn⟩,?_,hV,hReady⟩
      · intro hu
        have hh := List.mem_toFinset.mpr hu
        rw [he] at hh
        exact Finset.notMem_erase _ _ hh
      · rw [List.toFinset_cons,he,Finset.insert_erase hv]
    · exact ⟨[],List.nodup_nil,by simp [Finset.not_nonempty_iff_eq_empty.mp h],trivial⟩

theorem final_order (target : Finset V) (P : PartialRows D.parent D.root)
    (hParent : ∀ v ∈ target, v ∉ P.used → D.parent v ∈ target) :
    ∃ order : List V, order.Nodup ∧ (∀ v, v ∈ order ↔ v ∈ target ∧ v ∉ P.used) ∧
      PartialRows.ParentsReady D.parent P.used order ∧
      order.length = (target \ P.used.toFinset).card := by
  obtain ⟨l,hn,he,hr⟩ := D.tail_order (target \ P.used.toFinset) P.used
    (fun h => (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr P.root_used)) (by
      intro v hv
      obtain ⟨h,hu⟩ := Finset.mem_sdiff.mp hv
      by_cases hp : D.parent v ∈ P.used
      · exact Or.inl hp
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨hParent v h (by simpa using hu),by simpa using hp⟩))
  exact ⟨l,hn,fun v => by rw [← List.mem_toFinset,he,Finset.mem_sdiff,List.mem_toFinset],
    hr,by rw [← he,List.toFinset_card_of_nodup hn]⟩

end HarmoniousTrees.Compact.ParentDepth
