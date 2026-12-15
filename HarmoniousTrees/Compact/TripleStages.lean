module

public import HarmoniousTrees.Compact.LayerGrowth
public import HarmoniousTrees.Compact.IndexedRepairs

@[expose] public section

/-! Execute a rectangular allocation of triples. The induction records
the exact integer scale and the graph vertices touched before each level. -/

namespace HarmoniousTrees.Compact

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V} {levels batches : ℕ}

namespace StageBatch

theorem merge_footprint_iff {batches : List (StageBatch V)} {v : V} :
    v ∈ (merge batches).footprint ↔ ∃ A ∈ batches, v ∈ A.footprint := by
  induction batches with
  | nil => simp [merge,footprint]
  | cons a l ih =>
    have he : (merge (a::l)).footprint = a.footprint ∪ (merge l).footprint := by
      simp [merge,footprint,Finset.union_assoc,Finset.union_left_comm,Finset.union_comm]
    rw [he,Finset.mem_union,ih]
    simp

end StageBatch

structure TripleSchedule (base : PartialRows parent root)
    (t : Fin levels × Fin batches → OrdinaryTriple V)
    (ambient : Finset V) (K M : ℕ) (A B c : ℤ) : Prop where
  prepared : ∀ j, (t j).Prepared base K M
  mode : ∀ j, LayerMode K A B c (t j)
  domain : ∀ j, (t j).stage.footprint ⊆ ambient
  independent : Pairwise (fun i j => (t i).stage.Independent (t j).stage)
  ready : ∀ j, (t j).stage.Ready base
  parents : ∀ j v, v ∈ (t j).exposed → parent v ∈ base.used ∨
    ∃ i : Fin levels × Fin batches, i.1 < j.1 ∧ parent v ∈ (t i).stage.required
  positive : ∀ j v, v ∈ (t j).pos → parent v ∈ base.used ∧ base.value (parent v) = B
  negative : ∀ j v, v ∈ (t j).neg → parent v ∈ base.used ∧ base.value (parent v) = -A

structure TriplePrefix (base P : PartialRows parent root)
    (t : Fin levels × Fin batches → OrdinaryTriple V) (k : ℕ) (c H : ℤ) : Prop where
  kept : ∀ v ∈ base.used, v ∈ P.used ∧ P.value v = c^k*base.value v
  assigned : ∀ i : Fin levels × Fin batches, i.1.val < k → ∀ v ∈ (t i).stage.required, v ∈ P.used
  used : ∀ v ∈ P.used, v ∈ base.used ∨ ∃ i : Fin levels × Fin batches, i.1.val < k ∧ v ∈ (t i).stage.footprint
  temporary : ∀ v, v ∈ P.temporary ↔ v ∈ base.temporary ∧
    ¬ ∃ i : Fin levels × Fin batches, i.1.val < k ∧ v ∈ (t i).stage.restore
  balanced : P.Balanced 0
  bound : ∀ a ∈ P.rows.map Prod.snd, |a| ≤ H

namespace TripleSchedule

variable {base P : PartialRows parent root}
  {t : Fin levels × Fin batches → OrdinaryTriple V} {ambient : Finset V}
  {K M k : ℕ} {A B c H : ℤ}
  (S : TripleSchedule base t ambient K M A B c)
  (h : TriplePrefix base P t k c H)

include S h in
theorem current_ready (j : Fin levels × Fin batches) (hj : j.1.val = k) :
    (t j).stage.Ready P := by
  have hDis (i : Fin levels × Fin batches) (hi : i.1.val < k) :=
    S.independent (show i ≠ j by intro he; subst i; omega)
  constructor
  · intro v hv hu
    rcases h.used _ hu with hb|⟨i,hi,he⟩
    · exact (S.ready j).1 v hv hb
    · exact Finset.disjoint_left.mp (hDis i hi).1 he hv
  · intro v hv
    refine (h.temporary _).mpr ⟨(S.ready j).2 hv,?_⟩
    rintro ⟨i,hi,he⟩
    exact Finset.disjoint_left.mp (hDis i hi).2 he hv

include S h in
theorem current_inputs (j : Fin levels × Fin batches) (hj : j.1.val = k) :
    (t j).Inputs P A B := by
  constructor
  · intro v hv
    rcases List.mem_append.mp hv with hv|hv
    · rcases S.parents j v hv with hv|⟨i,hi,hv⟩
      · exact (h.kept _ hv).1
      · exact h.assigned i (hj ▸ (show i.1.val < j.1.val from hi)) _ hv
    · rcases List.mem_append.mp hv with hv|hv
      · exact (h.kept _ (S.positive j _ hv).1).1
      · exact (h.kept _ (S.negative j _ hv).1).1
  · rcases S.mode j with ⟨hc,_⟩|⟨_,_,hp,hn,_⟩
    · constructor
      · intro v hv
        obtain ⟨hu,he⟩ := S.positive j _ hv
        rw [(h.kept _ hu).2,hc,one_pow,one_mul,he]
      · intro v hv
        obtain ⟨hu,he⟩ := S.negative j _ hv
        rw [(h.kept _ hu).2,hc,one_pow,one_mul,he]
    · simp [hp,hn]

end TripleSchedule

end HarmoniousTrees.Compact
