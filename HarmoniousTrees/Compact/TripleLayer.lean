module

public import HarmoniousTrees.Compact.TripleInstall
public import HarmoniousTrees.Compact.LayerExecution

@[expose] public section

/-! Rescale all the previous rows once, then process a whole layer
of independent triples without increasing its bound between batches. -/

namespace HarmoniousTrees.Compact

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base : PartialRows parent root}

def layerCost (n K M : ℕ) (A B c H : ℤ) :=
  max (c*H) (closingLayerCap n (tripleSites K M A B) (tripleHeight K (c*H)))

def LayerMode (K : ℕ) (A B c : ℤ) (t : OrdinaryTriple V) : Prop :=
  (c = 1 ∧ (∀ s d : ℤ, 0 ≤ d → Nonempty (IntervalPath A B s d)) ∧ t.Supply K A B) ∨
  (A = 0 ∧ B = 1 ∧ t.pos = [] ∧ t.neg = [] ∧ (K.factorial : ℤ) ∣ c)

theorem PartialRows.Keeps_scale_mul {P R : PartialRows parent root}
    {c s : ℤ} (hc : c ≠ 0) (hs : s ≠ 0)
    (h : RoundPiece.Keeps (P.scaleRows s hs) R) :
    RoundPiece.Keeps (P.scaleRows (c*s) (mul_ne_zero hc hs)) (R.scaleRows c hc) := by
  intro v hv
  rw [scaleRows_used] at hv
  obtain ⟨hu,he⟩ := h v (by rw [scaleRows_used]; exact hv)
  exact ⟨by rw [scaleRows_used]; exact hu,by
    rw [R.scaleRows_value hc hu,he,P.scaleRows_value hs hv,P.scaleRows_value _ hv,mul_assoc]⟩

theorem OrdinaryTriple.inputs_scaled (t : OrdinaryTriple V) (P : PartialRows parent root)
    {K : ℕ} {A B c : ℤ} (hc : c ≠ 0) (hMode : LayerMode K A B c t)
    (h : t.Inputs P A B) : t.Inputs (P.scaleRows c hc) A B := by
  have hv : ∀ v ∈ t.exposed ++ (t.pos ++ t.neg), parent v ∈ (P.scaleRows c hc).used := by
    rw [PartialRows.scaleRows_used]
    exact h.1
  refine ⟨hv,?_⟩
  rcases hMode with ⟨he,_⟩|⟨_,_,hp,hn,_⟩
  · constructor
    · intro v hv
      rw [P.scaleRows_value hc (h.1 _ (List.mem_append_right _ (List.mem_append_left _ hv))),he,one_mul]
      exact h.2.1 v hv
    · intro v hv
      rw [P.scaleRows_value hc (h.1 _ (List.mem_append_right _ (List.mem_append_right _ hv))),he,one_mul]
      exact h.2.2 v hv
  · simp [hp,hn]

set_option maxHeartbeats 850000 in
theorem run_triple_layer (tasks : List (OrdinaryTriple V)) (K M : ℕ) (A B c : ℤ)
    (hC : 0 < c) (hAB : 0 ≤ A*B) (hMoves : B ≠ -A)
    (hPrepare : ∀ t ∈ tasks, t.Prepared base K M)
    (hMode : ∀ t ∈ tasks, LayerMode K A B c t)
    (hI : (tasks.map OrdinaryTriple.stage).Pairwise StageBatch.Independent)
    (ambient : Finset V) (hDomain : ∀ t ∈ tasks, t.stage.footprint ⊆ ambient)
    (P : PartialRows parent root) (s : ℤ) (hs : s ≠ 0)
    (hKeep : RoundPiece.Keeps (base.scaleRows s hs) P)
    (hAmbient : ∀ v ∈ P.used, v ∈ ambient)
    (hOld : P.Balanced 0)
    (H : ℤ) (hH : 0 ≤ H) (hB : ∀ a ∈ P.rows.map Prod.snd, |a| ≤ H)
    (hReady : ∀ t ∈ tasks, t.stage.Ready P)
    (hInputs : ∀ t ∈ tasks, t.Inputs P A B) :
    ∃ next : PartialRows parent root,
      (StageBatch.merge (tasks.map OrdinaryTriple.stage)).LayerStep P next 0
        (layerCost ambient.card K M A B c H) ∧
      ∀ v ∈ P.used, next.value v = c*P.value v := by
  let R := P.scaleRows c hC.ne'
  have hUse : R.used = P.used := P.scaleRows_used hC.ne'
  have hR : R.Balanced 0 := by simpa only [mul_zero] using P.scaleRows_balanced hC.ne' hOld
  have hBR : ∀ a ∈ R.rows.map Prod.snd, |a| ≤ c*H := by
    intro a ha
    rw [show R.rows.map Prod.snd = _ from P.scaleRows_values hC.ne'] at ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    rw [abs_mul,abs_of_pos hC]
    exact mul_le_mul_of_nonneg_left (hB b hb) hC.le
  let cost := closingLayerCap ambient.card (tripleSites K M A B) (tripleHeight K (c*H))
  have hInstall (t) (ht : t ∈ tasks) : t.stage.Installable R ambient cost 0 := by
    apply t.install (hPrepare t ht) R (c*s) (mul_ne_zero hC.ne' hs)
      (PartialRows.Keeps_scale_mul hC.ne' hs hKeep) (c*H) A B (mul_nonneg hC.le hH) hBR
      (t.inputs_scaled P hC.ne' (hMode t ht) (hInputs t ht)) hAB hMoves _ ambient (hDomain t ht)
    rcases hMode t ht with ⟨_,hp⟩|⟨ha,hb,hp,hn,hd⟩
    · exact Or.inl hp
    refine Or.inr ⟨ha,hb,hp,hn,dvd_mul_of_dvd_left hd _,?_⟩
    intro v hv
    rw [show R.value (parent v) = _ from
      P.scaleRows_value hC.ne' ((hInputs t ht).1 v (List.mem_append_left _ hv))]
    exact dvd_mul_of_dvd_left hd _
  obtain ⟨Q,hQ⟩ := StageBatch.exists_stage_patch _ hI R R (RoundPiece.Keeps.refl _)
    ambient (by rw [hUse]; exact hAmbient) (by
      intro t ht
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
      exact hDomain a ha) cost 0 hR (by
      intro t ht
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
      exact ⟨by rw [hUse]; exact (hReady a ha).1,(hReady a ha).2⟩) (by
      intro t ht
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
      exact hInstall a ha)
  have keep (v) (hv : v ∈ P.used) : Q.apply.value v = c*P.value v :=
    (Q.value_kept v (hUse.symm ▸ hv)).trans (P.scaleRows_value hC.ne' hv)
  refine ⟨Q.apply,⟨?_,⟨c,hC,keep⟩,?_,?_,?_,hQ.balanced,?_⟩,keep⟩
  · intro v hv
    rw [Q.used_append,hUse]
    exact List.mem_append_left _ hv
  · intro v hv
    rw [Q.used_append]
    exact List.mem_append_right _ (List.mem_toFinset.mp (hQ.required hv))
  · intro v hv
    rw [Q.used_append,hUse,List.mem_append] at hv
    exact hv.imp id (fun h => hQ.footprint (List.mem_toFinset.mpr h))
  · change (P.temporary \ Q.restore) ∪ Q.newTemporary = _
    rw [hQ.no_temp,Finset.union_empty,hQ.restore]
  · intro a ha
    rw [Q.values_append,List.mem_append] at ha
    exact ha.elim (fun h => le_max_of_le_left (hBR a h)) (fun h => le_max_of_le_right (hQ.magnitude a h))

end HarmoniousTrees.Compact
