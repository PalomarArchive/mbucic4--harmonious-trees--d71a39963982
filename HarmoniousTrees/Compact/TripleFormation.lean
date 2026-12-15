module

public import HarmoniousTrees.Compact.TripleSupplies
public import HarmoniousTrees.Compact.ExposedPacking
public import HarmoniousTrees.Compact.TripleStages

@[expose] public section

/-! Combine the three disjoint closing assignments, a chunk of ordinary
vertices and the assigned direct hub leaves. -/

namespace HarmoniousTrees.Compact

variable {V J : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base : PartialRows parent root} {target ambient U : Finset V}
  {K M levels batches : ℕ} {A B c : ℤ}

namespace OrdinaryTriple

theorem mem_required (t : OrdinaryTriple V) (v : V) :
    v ∈ t.stage.required ↔ v ∈ t.exposed ∨ ∃ i, v ∈ t.keys i := by
  simp only [stage,Finset.mem_union,List.mem_toFinset,Fin.exists_fin_succ]
  simp
  tauto

theorem mem_restore (t : OrdinaryTriple V) (v : V) :
    v ∈ t.stage.restore ↔ ∃ i, v ∈ t.restore i := by
  simp only [stage,Finset.mem_union,Fin.exists_fin_succ]
  simp
  tauto

theorem shape_valid (t : OrdinaryTriple V)
    (hK : Pairwise (fun i j => Disjoint (t.keys i) (t.keys j)))
    (hR : Pairwise (fun i j => Disjoint (t.restore i) (t.restore j)))
    (hExp : ∀ i, Disjoint t.exposed.toFinset (t.keys i))
    (hPool : ∀ i, Disjoint t.pool (t.keys i))
    (hCross : Disjoint t.exposed.toFinset t.pool) :
    t.shape.Pairwise PreparedClosing.shapeDisjoint := by
  simp only [shape,List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq,List.Pairwise.nil,and_true]
  exact ⟨⟨⟨hExp _,by simp⟩,⟨hCross,by simp⟩,⟨hExp _,by simp⟩,⟨hExp _,by simp⟩⟩,
    ⟨⟨(hPool _).symm,by simp⟩,⟨hK (by decide),hR (by decide)⟩,⟨hK (by decide),hR (by decide)⟩⟩,
    ⟨⟨hPool _,by simp⟩,⟨hPool _,by simp⟩⟩,⟨⟨hK (by decide),hR (by decide)⟩,by simp⟩⟩

end OrdinaryTriple

structure ClosingFields (J : Type*) (base : PartialRows parent root) (target U : Finset V) (K : ℕ) where
  keys : J × Fin 3 → Finset V
  restore : J × Fin 3 → Finset V
  prepared : ∀ i, ReusableClosing base (keys i) (restore i) K
  keysDisjoint : Pairwise (fun i j => Disjoint (keys i) (keys j))
  restoreDisjoint : Pairwise (fun i j => Disjoint (restore i) (restore j))
  targetKeys : ∀ i, keys i ⊆ target
  fresh : ∀ i v, v ∈ keys i → v ∉ base.used
  temporary : ∀ i, restore i ⊆ base.temporary
  exposed : ∀ i, Disjoint U (keys i)
  targetExposed : U ⊆ target
  free : ∀ v ∈ U, v ∉ base.used

namespace ClosingFields

variable (F : ClosingFields (Fin levels × Fin batches) base target U K)
  (X : ExposedPacking parent base.used.toFinset U levels batches M)
  (L : TripleSupplies (Fin levels × Fin batches) base target ambient K A B c)

noncomputable def task (j : Fin levels × Fin batches) : OrdinaryTriple V where
  exposed := (X.chunk j).toList
  pos := L.pos j
  neg := L.neg j
  keys i := F.keys (j,i)
  restore i := F.restore (j,i)

theorem required_iff (j) (v : V) :
    v ∈ (F.task X L j).stage.required ↔ v ∈ X.chunk j ∨ ∃ i, v ∈ F.keys (j,i) := by
  rw [OrdinaryTriple.mem_required]
  simp only [task,Finset.mem_toList]

theorem restore_iff (j) (v : V) :
    v ∈ (F.task X L j).stage.restore ↔ ∃ i, v ∈ F.restore (j,i) :=
  OrdinaryTriple.mem_restore _ _

theorem sub_target (j) : (F.task X L j).stage.required ⊆ target := by
  intro v hv
  rcases (F.required_iff X L j v).mp hv with h|⟨i,h⟩
  · exact F.targetExposed (X.domain j h)
  · exact F.targetKeys _ h

theorem optional_outside (j) : (F.task X L j).stage.optional ⊆ ambient \ target := L.subset j

theorem task_prepared (j) : (F.task X L j).Prepared base K M := by
  have hEx : (F.task X L j).exposed.toFinset ⊆ U := by
    simpa only [task,Finset.toList_toFinset] using X.domain j
  have hOut : Disjoint (F.task X L j).pool target := by
    exact Finset.disjoint_left.mpr (fun _ hv => (Finset.mem_sdiff.mp (L.subset j hv)).2)
  refine ⟨fun i => F.prepared (j,i),by simpa only [task,Finset.length_toList] using X.size j,
    OrdinaryTriple.shape_valid _ ?_ ?_ ?_ ?_ ?_,Finset.nodup_toList _,L.nodup j⟩
  · exact fun {_ _} h => F.keysDisjoint (fun he => h (congrArg Prod.snd he))
  · exact fun {_ _} h => F.restoreDisjoint (fun he => h (congrArg Prod.snd he))
  · exact fun i => Disjoint.mono_left hEx (F.exposed (j,i))
  · exact fun i => Disjoint.mono_right (F.targetKeys (j,i)) hOut
  · exact Disjoint.mono_left (hEx.trans F.targetExposed) hOut.symm

theorem independent : Pairwise (fun i j => (F.task X L i).stage.Independent (F.task X L j).stage) := by
  intro i j hij
  have hFoot : Disjoint (F.task X L i).stage.required (F.task X L j).stage.required := by
    apply Finset.disjoint_left.mpr
    intro v hi hj
    rcases (F.required_iff X L i v).mp hi with hi|⟨a,hi⟩ <;>
      rcases (F.required_iff X L j v).mp hj with hj|⟨b,hj⟩
    · exact Finset.disjoint_left.mp (X.disjoint hij) hi hj
    · exact Finset.disjoint_left.mp (F.exposed _) (X.domain i hi) hj
    · exact Finset.disjoint_left.mp (F.exposed _) (X.domain j hj) hi
    · exact Finset.disjoint_left.mp (F.keysDisjoint (show (i,a) ≠ (j,b) from
        fun he => hij (congrArg Prod.fst he))) hi hj
  constructor
  · rw [StageBatch.footprint,StageBatch.footprint,Finset.disjoint_union_left,
      Finset.disjoint_union_right,Finset.disjoint_union_right]
    refine ⟨⟨hFoot,?_⟩,?_,L.disjoint hij⟩
    · exact Finset.disjoint_left.mpr (fun _ hv hu =>
        (Finset.mem_sdiff.mp (L.subset j hu)).2 (F.sub_target X L i hv))
    · exact Finset.disjoint_left.mpr (fun _ hv hu =>
        (Finset.mem_sdiff.mp (L.subset i hv)).2 (F.sub_target X L j hu))
  · apply Finset.disjoint_left.mpr
    intro v hi hj
    obtain ⟨a,ha⟩ := (F.restore_iff X L i v).mp hi
    obtain ⟨b,hb⟩ := (F.restore_iff X L j v).mp hj
    exact Finset.disjoint_left.mp (F.restoreDisjoint (show (i,a) ≠ (j,b) from
      fun he => hij (congrArg Prod.fst he))) ha hb

end ClosingFields
end HarmoniousTrees.Compact
