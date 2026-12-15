module

public import HarmoniousTrees.Compact.WindowSite
public import HarmoniousTrees.Compact.HeldAllocation

@[expose] public section

/-! The untouched intervals have disjoint held forests. The temporary
edges belonging to the saved path survive all closing groups. -/

namespace HarmoniousTrees.Compact.WindowIndex

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J]
  {T : SimpleGraph V} {D : ParentDepth V} {n s w K : ℕ}

noncomputable def savedSet (P : PartialRows D.parent D.root)
    (m : WindowIndex n s J w → MarkedPath D.parent) : Finset V :=
  Finset.univ.biUnion fun a : Fin s => D.heldSet P.used.toFinset (m (.inl (.inr a))).inside

def boundary (m : WindowIndex n s J w → MarkedPath D.parent) : Finset V :=
  Finset.univ.image (fun a : Fin s => (m (.inl (.inr a))).lower)

set_option maxHeartbeats 1300000 in
theorem allocation (O : RootedOrientation T D.root)
    (hA : ∀ v : {v : V // v ≠ D.root}, D.parent v.val = O.parent v)
    (P : PartialRows D.parent D.root) (target trunk : Finset V)
    (m : WindowIndex n s (J × Fin 3) w → MarkedPath D.parent)
    (B : ∀ j, WindowBundle D (fun a => m (.inr (j,a))) K)
    (hPred : ∀ j, (B j).job.predicate P)
    (hDis : Pairwise (fun i j => Disjoint (m i).path.windowSites (m j).path.windowSites))
    (hull : WindowIndex n s (J × Fin 3) w → Finset V)
    (hPair : Pairwise (fun i j => Disjoint (hull i) (hull j)))
    (hSize : ∀ i, (hull i).card ≤ K) (hIn : ∀ i, hull i ⊆ target)
    (hLocal : ∀ i ∈ hold, LocalWindow D P (m i) (hull i))
    (hTmp : P.temporary = hold.image (fun i => (m i).lower))
    (hCover : ∀ v ∈ trunk, v ∈ P.used ∨ ∃ i ∈ hold, v ∈ (m i).inside) :
    ∃ R : HeldAllocation J D P target (savedSet P m) (boundary m) (windowWidth K),
      ∀ v ∈ trunk, v ∉ D.heldRegion P.used.toFinset R.starts → v ∈ P.used := by
  classical
  let starts := hold.biUnion (fun i => (m i).inside)
  let keys (j) := D.heldSet P.used.toFinset (Finset.univ.biUnion (fun a => (m (.inr (j,a))).inside))
  let restore (j) := Finset.univ.image (fun a => (m (.inr (j,a))).lower)
  let held (i) := D.heldSet P.used.toFinset (m i).inside
  have hk (j v) : v ∈ keys j ↔ ∃ a, v ∈ held (.inr (j,a)) := by
    simp only [keys,held,ParentDepth.mem_heldSet,D.heldRegion_biUnion,Finset.mem_univ,true_and]
  have hs (v) : v ∈ savedSet P m ↔ ∃ a : Fin s, v ∈ held (.inl (.inr a)) := by
    simp only [savedSet,held,Finset.mem_biUnion,Finset.mem_univ,true_and]
  have hl (j v) : v ∈ restore j ↔ ∃ a, (m (.inr (j,a))).lower = v := by
    simp [restore]
  have hReady (j) : ReusableClosing P (keys j) (restore j) (windowWidth K) :=
    (B j).closing O hA P (fun a => hull (.inr (j,a)))
      (fun {i k} h => hPair (fun he => h (congrArg Prod.snd (Sum.inr.inj he))))
      (fun _ => hSize _) (fun a => hLocal _ (closing_mem j a)) (hPred j)
  have hSub (i) (hi : i ∈ hold) : held i ⊆ hull i := (hLocal i hi).held
  have hSep {i j} (hi : i ∈ hold) (hj : j ∈ hold) (h : i ≠ j) : Disjoint (held i) (held j) :=
    Disjoint.mono (hSub _ hi) (hSub _ hj) (hPair h)
  have hTemp (v) : v ∈ P.temporary ↔ v ∈ boundary m ∨ ∃ j, v ∈ restore j := by
    rw [hTmp,Finset.mem_image,hold_iff]
    simp only [boundary,Finset.mem_image,Finset.mem_univ,true_and,hl]
  have hAway (v) (hv : v ∈ boundary m) (j) (hj : v ∈ restore j) : False := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨b,hb⟩ := (hl j _).mp hj
    cases MarkedPath.lower_injective hDis hb
  refine ⟨⟨starts,keys,restore,hReady,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro i j h
    apply Finset.disjoint_left.mpr
    intro v hi hj
    obtain ⟨a,ha⟩ := (hk _ _).mp hi
    obtain ⟨b,hb⟩ := (hk _ _).mp hj
    exact Finset.disjoint_left.mp (hSep (closing_mem i a) (closing_mem j b)
      (fun he => h (congrArg Prod.fst (Sum.inr.inj he)))) ha hb
  · intro i j h
    apply Finset.disjoint_left.mpr
    intro v hi hj
    obtain ⟨a,rfl⟩ := (hl _ _).mp hi
    obtain ⟨b,hb⟩ := (hl _ _).mp hj
    exact h (congrArg Prod.fst (Sum.inr.inj (MarkedPath.lower_injective hDis hb.symm)))
  · intro j v hv
    obtain ⟨a,ha⟩ := (hk _ _).mp hv
    exact hIn _ (hSub _ (closing_mem j a) ha)
  · intro v hv
    obtain ⟨a,ha⟩ := (hs _).mp hv
    exact hIn _ (hSub _ (saved_mem a) ha)
  · intro j
    apply Finset.disjoint_left.mpr
    intro v hv hj
    obtain ⟨a,ha⟩ := (hs _).mp hv
    obtain ⟨b,hb⟩ := (hk _ _).mp hj
    exact Finset.disjoint_left.mp (hSep (saved_mem a) (closing_mem j b) (by simp)) ha hb
  · intro v
    rw [D.heldRegion_biUnion,hold_iff,hs]
    simp only [hk,held,ParentDepth.mem_heldSet]
  · exact fun j v hv => (hTemp v).mpr (.inr ⟨j,hv⟩)
  · intro v
    refine ⟨fun hv => ⟨(hTemp v).mpr (.inl hv),fun ⟨j,hj⟩ => hAway _ hv _ hj⟩,
      fun h => ((hTemp v).mp h.1).resolve_right h.2⟩
  · intro v hv hn
    rcases hCover v hv with h|⟨i,hi,hv⟩
    · exact h
    exact (hn (D.held_not_fixed_start (Finset.mem_biUnion.mpr ⟨i,hi,hv⟩)
      (fun h => (hLocal i hi).fresh _ hv (List.mem_toFinset.mp h)))).elim

end HarmoniousTrees.Compact.WindowIndex
