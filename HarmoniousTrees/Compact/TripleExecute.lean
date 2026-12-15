module

public import HarmoniousTrees.Compact.TripleStages

@[expose] public section

/-! Induct over levels in the ordinary construction. -/

namespace HarmoniousTrees.Compact.TripleSchedule

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {levels batches : ℕ} {base : PartialRows parent root}
  {t : Fin levels × Fin batches → OrdinaryTriple V} {ambient : Finset V}
  {K M : ℕ} {A B c : ℤ} (S : TripleSchedule base t ambient K M A B c)

def layer (t : Fin levels × Fin batches → OrdinaryTriple V) (k : Fin levels) :=
  List.ofFn (fun j => t (k,j))

theorem mem_layer {k : Fin levels} {a : OrdinaryTriple V} :
    a ∈ layer t k ↔ ∃ j, t (k,j) = a := List.mem_ofFn

def stageAt (t : Fin levels × Fin batches → OrdinaryTriple V) (k : Fin levels) :=
  StageBatch.merge ((layer t k).map OrdinaryTriple.stage)

theorem required_at {k : Fin levels} {v : V} :
    v ∈ (stageAt t k).required ↔ ∃ j, v ∈ (t (k,j)).stage.required := by
  rw [stageAt,StageBatch.merge_required_iff]
  simp [mem_layer]

theorem footprint_at {k : Fin levels} {v : V} :
    v ∈ (stageAt t k).footprint ↔ ∃ j, v ∈ (t (k,j)).stage.footprint := by
  rw [stageAt,StageBatch.merge_footprint_iff]
  simp [mem_layer]

theorem restore_at {k : Fin levels} {v : V} :
    v ∈ (stageAt t k).restore ↔ ∃ j, v ∈ (t (k,j)).stage.restore := by
  rw [stageAt,StageBatch.merge_restore_iff]
  simp [mem_layer]

theorem before_succ {k : ℕ} (hk : k < levels) (p : Fin levels × Fin batches → Prop) :
    (∃ i : Fin levels × Fin batches, i.1.val < k+1 ∧ p i) ↔
    (∃ i : Fin levels × Fin batches, i.1.val < k ∧ p i) ∨ ∃ j, p (⟨k,hk⟩,j) := by
  constructor
  · rintro ⟨⟨i,j⟩,hi,h⟩
    change i.val < k+1 at hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|h'
    · exact Or.inl ⟨(i,j),h',h⟩
    · have he : i = ⟨k,hk⟩ := Fin.ext h'
      exact Or.inr ⟨j,he ▸ h⟩
  · rintro (⟨i,hi,h⟩|⟨j,h⟩)
    · exact ⟨i,Nat.lt_succ_of_lt hi,h⟩
    · exact ⟨(⟨k,hk⟩,j),Nat.lt_succ_self _,h⟩

theorem next_prefix {k : ℕ} (hk : k < levels)
    {P R : PartialRows parent root} {H H' : ℤ}
    (h : TriplePrefix base P t k c H)
    (step : (stageAt t ⟨k,hk⟩).LayerStep P R 0 H')
    (hScale : ∀ v ∈ P.used, R.value v = c*P.value v) :
    TriplePrefix base R t (k+1) c H' := by
  refine ⟨?_,?_,?_,?_,step.balanced,step.magnitude⟩
  · intro v hv
    obtain ⟨hu,he⟩ := h.kept v hv
    exact ⟨step.keep v hu,by rw [hScale v hu,he,pow_succ',mul_assoc]⟩
  · rintro ⟨i,j⟩ hi v hv
    change i.val < k+1 at hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|h'
    · exact step.keep _ (h.assigned (i,j) h' v hv)
    · have he : i = ⟨k,hk⟩ := Fin.ext h'
      apply step.assigned
      rw [required_at]
      exact ⟨j,he ▸ hv⟩
  · intro v hv
    rw [before_succ hk (fun i => v ∈ (t i).stage.footprint)]
    rcases step.fresh v hv with hv|hv
    · exact (h.used v hv).imp id Or.inl
    · exact Or.inr (Or.inr (footprint_at.mp hv))
  · intro v
    rw [step.temporary,Finset.mem_sdiff,h.temporary,restore_at,
      before_succ hk (fun i => v ∈ (t i).stage.restore)]
    rw [not_or,and_assoc]

include S in
set_option maxHeartbeats 850000 in
theorem execute (hc : 0 < c) (hAB : 0 ≤ A*B) (hMoves : B ≠ -A)
    (hUse : ∀ v ∈ base.used, v ∈ ambient) (hOld : base.Balanced 0)
    (H : ℤ) (hH : 0 ≤ H) (hB : ∀ a ∈ base.rows.map Prod.snd, |a| ≤ H) :
    ∃ P : PartialRows parent root, TriplePrefix base P t levels c
      (layerHeight ambient.card K M A B c H levels) := by
  have run (k) (hk : k ≤ levels) : ∃ P : PartialRows parent root, TriplePrefix base P t k c
      (layerHeight ambient.card K M A B c H k) := by
    induction k with
    | zero =>
      exact ⟨base,⟨fun v hv => ⟨hv,by simp⟩,by simp,fun _ hv => Or.inl hv,by simp,hOld,hB⟩⟩
    | succ k ih =>
      obtain ⟨P,h⟩ := ih (by omega)
      let x : Fin levels := ⟨k,hk⟩
      have hKeep : RoundPiece.Keeps (base.scaleRows (c^k) (pow_ne_zero _ hc.ne')) P := by
        intro v hv
        rw [PartialRows.scaleRows_used] at hv
        exact ⟨(h.kept _ hv).1,by rw [(h.kept _ hv).2,base.scaleRows_value _ hv]⟩
      have hUse' (v) (hv : v ∈ P.used) : v ∈ ambient := by
        rcases h.used _ hv with hv|⟨i,_,hi⟩
        · exact hUse v hv
        · exact S.domain i hi
      have hInd : ((layer t x).map OrdinaryTriple.stage).Pairwise StageBatch.Independent := by
        rw [List.pairwise_map]
        apply List.pairwise_ofFn.mpr
        intro a b hab
        exact S.independent (show (x,a) ≠ (x,b) from fun he => hab.ne (congrArg Prod.snd he))
      obtain ⟨R,hR,hScale⟩ := run_triple_layer (base := base) (layer t x) K M A B c hc hAB hMoves
        (by intro a ha; obtain ⟨j,rfl⟩ := mem_layer.mp ha; exact S.prepared _)
        (by intro a ha; obtain ⟨j,rfl⟩ := mem_layer.mp ha; exact S.mode _) hInd ambient
        (by intro a ha; obtain ⟨j,rfl⟩ := mem_layer.mp ha; exact S.domain _)
        P (c^k) (pow_ne_zero _ hc.ne') hKeep hUse' h.balanced _
        (layerHeight_nonneg hc.le hH k) h.bound
        (by intro a ha; obtain ⟨j,rfl⟩ := mem_layer.mp ha; exact S.current_ready h (x,j) rfl)
        (by intro a ha; obtain ⟨j,rfl⟩ := mem_layer.mp ha; exact S.current_inputs h (x,j) rfl)
      exact ⟨R,next_prefix hk h hR hScale⟩
  exact run levels le_rfl

end HarmoniousTrees.Compact.TripleSchedule
