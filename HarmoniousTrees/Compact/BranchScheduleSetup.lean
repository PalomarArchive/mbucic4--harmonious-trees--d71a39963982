module

public import HarmoniousTrees.Compact.RetainedBranch
public import HarmoniousTrees.Compact.PreparedRepair

@[expose] public section

/-! Schedule the branch preliminaries across the selected disjoint
sibling blocks and retain the prepared packets for the repair stage. -/

namespace HarmoniousTrees.Compact.RetainedBranch

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J]
  {D : ParentDepth V}

def setup (B : RetainedBranch D) (reserve : Finset ℤ) : SetupJob D.parent D.root :=
  if h : B.site = D.root then SetupJob.glue [] else B.geometry.setupJob reserve

theorem setup_keys_in_hull (B : RetainedBranch D) (reserve : Finset ℤ) :
    (B.setup reserve).keys ⊆ B.hull := by
  unfold setup
  split
  · exact Finset.empty_subset _
  · exact (B.geometry.setupJob reserve).keys_guard.trans (B.setup_guard_subset reserve)

theorem setup_guard_in_hull (B : RetainedBranch D) (reserve : Finset ℤ) :
    (B.setup reserve).guard ⊆ B.hull := by
  unfold setup
  split
  · exact Finset.empty_subset _
  · exact B.setup_guard_subset reserve

theorem setup_no_temp (B : RetainedBranch D) (reserve : Finset ℤ) :
    (B.setup reserve).temporary = ∅ := by
  unfold setup
  split <;> rfl

theorem setup_predicate (B : RetainedBranch D) (reserve : Finset ℤ)
    (P : PartialRows D.parent D.root) (h : (B.setup reserve).predicate P) :
    B.site = D.root ∨ (B.geometry.setupJob reserve).predicate P := by
  unfold setup at h
  split at h
  · exact Or.inl ‹B.site = D.root›
  · exact Or.inr h

theorem setup_installable (B : RetainedBranch D) (base : PartialRows D.parent D.root)
    (ambient : Finset V) (reserve : Finset ℤ) (C : ℤ) (hSite : B.site ∈ base.used)
    (hC : 2*((22*(11+ambient.card+reserve.card)+1 : ℕ):ℤ)+5*|base.value B.site| ≤ C) :
    (B.setup reserve).Installable base ambient reserve C := by
  unfold setup
  split
  · intro P hK hA _
    exact SetupJob.exists_setup_schedule [] .nil base P hK ambient reserve C hA (by simp) (by simp) (by simp)
  · exact B.geometry.setupJob_installable base ambient reserve C hSite
      (base.value_nonzero_of_ne_root hSite ‹B.site ≠ D.root›) hC

theorem preliminary_free (B : RetainedBranch D) (reserve : Finset ℤ) (i : Fin 3) :
    B.geometry.free i ∉ (B.setup reserve).keys := by
  unfold setup
  split
  · exact Finset.notMem_empty _
  · rintro h
    obtain ⟨j,he⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp h)
    exact B.geometry.free_ne_preliminary i j he.symm

theorem preliminary_spare (B : RetainedBranch D) (reserve : Finset ℤ) :
    B.geometry.below 7 ∉ (B.setup reserve).keys := by
  unfold setup
  split
  · exact Finset.notMem_empty _
  · rintro h
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp h)
    fin_cases j <;> simp [SimulatedPlace.preliminary] at hj
    all_goals first | exact B.geometry.disjoint _ _ hj
                    | exact (by decide : (_ : Fin 8) ≠ 7) (B.geometry.below_injective hj)

theorem exists_all_branch_setups (branch : J → RetainedBranch D)
    (hDis : Pairwise (fun a b => Disjoint (branch a).hull (branch b).hull))
    (base : PartialRows D.parent D.root) (hB : base.Balanced 0)
    (ambient : Finset V) (reserve : Finset ℤ) (C : ℤ)
    (hUse : ∀ v ∈ base.used, v ∈ ambient) (hHull : ∀ j, (branch j).hull ⊆ ambient)
    (hFresh : ∀ j v, v ∈ (branch j).hull → v ∉ base.used)
    (hSite : ∀ j, (branch j).site ∈ base.used)
    (hC : ∀ j, 2*((22*(11+ambient.card+reserve.card)+1 : ℕ):ℤ)+5*|base.value (branch j).site| ≤ C) :
    ∃ ready : PartialRows D.parent D.root,
      RoundPiece.Keeps base ready ∧ ready.Balanced 0 ∧ ready.temporary = base.temporary ∧
      (∀ a ∈ ready.rows.map Prod.snd, a ∈ base.rows.map Prod.snd ∨ a ∉ reserve ∧ |a| ≤ C) ∧
      (∀ v, v ∈ ready.used ↔ v ∈ base.used ∨ ∃ j, v ∈ ((branch j).setup reserve).keys) ∧
      ∀ j, ∃ F : FreePacket ready,
        F.temporary = ∅ ∧ F.head = (branch j).geometry.children 7 ∧ F.spare = (branch j).geometry.below 7 ∧
        F.spare ∉ ready.used ∧ F.spare ∈ (branch j).hull ∧
        (∀ v ∈ F.rows.map Prod.fst, v ∈ (branch j).hull) ∧
        (∀ x ∈ F.rows.map Prod.snd, x ∈ ready.rows.map Prod.snd) ∧
        (∀ x ∈ F.rows.map Prod.snd, x = 0 ∨ x = ready.value (branch j).site ∨ x ∉ reserve) := by
  classical
  let jobs := (Finset.univ : Finset J).toList.map (fun j => (branch j).setup reserve)
  have hJobs : jobs.Pairwise (fun A B => Disjoint A.keys B.guard) := by
    rw [List.pairwise_map]
    exact (Finset.univ : Finset J).nodup_toList.imp (fun {a b} h => Disjoint.mono
      ((branch a).setup_keys_in_hull reserve) ((branch b).setup_guard_in_hull reserve) (hDis h))
  obtain ⟨Q,hQ⟩ := SetupJob.exists_setup_schedule jobs hJobs base base (RoundPiece.Keeps.refl _)
    ambient reserve C hUse
    (fun A hA => by
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hA
      exact ((branch j).setup_keys_in_hull reserve).trans (hHull j))
    (fun A hA v hV => by
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hA
      exact hFresh j v ((branch j).setup_guard_in_hull reserve hV))
    (fun A hA => by
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hA
      exact (branch j).setup_installable _ _ _ _ (hSite j) (hC j))
  have hDomain (v : V) : v ∈ Q.apply.used ↔ v ∈ base.used ∨ ∃ j, v ∈ ((branch j).setup reserve).keys := by
    rw [hQ.used_iff,SetupJob.glue_keys_iff]
    constructor
    · rintro (hv|⟨A,hA,hv⟩)
      · exact Or.inl hv
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hA
        exact Or.inr ⟨j,hv⟩
    · rintro (hv|⟨j,hj⟩)
      · exact Or.inl hv
      · exact Or.inr ⟨_,List.mem_map_of_mem (by simp),hj⟩
  refine ⟨Q.apply,(RoundPiece.Keeps.refl _).extend Q,hQ.balanced.balance hB (by simp),?_,?_,hDomain,?_⟩
  · ext v
    rw [hQ.temporary_iff,SetupJob.glue_temporary_iff]
    refine ⟨fun h => h.elim id ?_,Or.inl⟩
    rintro ⟨A,hA,hv⟩
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hA
    exact (Finset.notMem_empty _ ((branch j).setup_no_temp reserve ▸ hv)).elim
  · intro a ha
    rw [Q.values_append,List.mem_append] at ha
    exact ha.imp id (hQ.bounds a)
  · intro j
    have hJob : (branch j).setup reserve ∈ jobs := List.mem_map_of_mem (by simp)
    have hPrepared := (branch j).setup_predicate reserve Q.apply (SetupJob.glue_predicate hQ.prepared hJob)
    have hKeptFresh (v : V) (hv : v ∈ (branch j).hull) (hn : v ∉ ((branch j).setup reserve).keys) :
        v ∉ Q.apply.used := by
      intro he
      rcases (hDomain v).mp he with he|⟨k,hk⟩
      · exact hFresh j v hv he
      · by_cases h : k = j
        · exact hn (h ▸ hk)
        · exact Finset.disjoint_left.mp (hDis h) ((branch k).setup_keys_in_hull reserve hk) hv
    exact (branch j).exists_packet Q.apply reserve hPrepared
      (fun i => hKeptFresh _ ((branch j).free_mem_hull i) ((branch j).preliminary_free reserve i))
      (hKeptFresh _ ((branch j).below_mem_hull 7) ((branch j).preliminary_spare reserve))

end HarmoniousTrees.Compact.RetainedBranch
