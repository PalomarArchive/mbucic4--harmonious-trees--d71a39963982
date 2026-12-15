module

public import HarmoniousTrees.Compact.WindowSideRegion

@[expose] public section

/-! A group takes one bare path, or three paths with equal child counts.
In either case its setup job owns exactly its endpoints. -/

namespace HarmoniousTrees.Compact

variable {V I : Type*} [Fintype V] [DecidableEq V] {D : ParentDepth V}
  {parent : V → V} {root : V} {w K : ℕ}

namespace MarkedPath

def freeJob (m : MarkedPath parent) : SetupJob parent root :=
  SetupJob.independentEndpoints [m.upper,m.lower] m.endpoints (by simp [endpoints])

theorem freeJob_installable (m : MarkedPath parent) (base : PartialRows parent root)
    (ambient : Finset V) (reserve : Finset ℤ) (K : ℕ) (C : ℤ) (hC : 0 ≤ C) :
    m.freeJob.Installable base ambient reserve (endpointCost K ambient.card reserve.card C) := by
  apply SetupJob.independentEndpoints_installable
  · simp [m.upper_ne_lower]
  · simp only [List.length_cons,List.length_nil,endpointCost]
    refine le_add_of_nonneg_of_le hC ?_
    have h : (1:ℤ) ≤ ((6+2*K:ℕ):ℤ) := by omega
    exact le_trans (show (((ambient.card+reserve.card+(0+1+1):ℕ):ℤ)) ≤
      ((37+6*(ambient.card+reserve.card)+3*K:ℕ):ℤ) by omega)
      (le_mul_of_one_le_left (by positivity) h)

theorem freeJob_keys (m : MarkedPath parent) :
    (m.freeJob (root := root)).keys = m.endpoints := by
  simp [freeJob,SetupJob.independentEndpoints,endpoints]

theorem freeJob_positive (m : MarkedPath parent) {R : PartialRows parent root}
    (h : m.freeJob.predicate R) : 0 < R.value m.upper ∧ 0 < R.value m.lower :=
  ⟨(h m.upper (by simp)).2,(h m.lower (by simp)).2⟩

end MarkedPath

structure WindowBundle (D : ParentDepth V) (m : Fin w → MarkedPath D.parent) (K : ℕ) where
  job : SetupJob D.parent D.root
  keys : ∀ v, v ∈ job.keys ↔ ∃ a, v ∈ (m a).endpoints
  guard : job.guard = job.keys
  temp : job.temporary = job.keys
  install : ∀ (base : PartialRows D.parent D.root) (ambient : Finset V) (reserve : Finset ℤ)
    (C : ℤ), 0 ≤ C → job.Installable base ambient reserve (endpointCost K ambient.card reserve.card C)
  closing : ∀ {T : SimpleGraph V} (O : RootedOrientation T D.root),
    (∀ v : {v : V // v ≠ D.root}, D.parent v.val = O.parent v) →
    ∀ (R : PartialRows D.parent D.root) (hull : Fin w → Finset V),
    Pairwise (fun i j => Disjoint (hull i) (hull j)) → (∀ i, (hull i).card ≤ K) →
    (∀ i, LocalWindow D R (m i) (hull i)) → job.predicate R →
    ReusableClosing R (D.heldSet R.used.toFinset (Finset.univ.biUnion (fun a => (m a).inside)))
      (Finset.univ.image (fun a => (m a).lower)) (windowWidth K)

namespace WindowBundle

def bare (m : Fin 1 → MarkedPath D.parent) (K : ℕ) (hLong : (m 0).slice = PathSlice.long)
    (B : (m 0).path.Bare) : WindowBundle D m K where
  job := (m 0).freeJob
  keys := by
    intro v
    rw [MarkedPath.freeJob_keys]
    exact ⟨fun h => ⟨0,h⟩,by rintro ⟨i,hi⟩; rwa [Subsingleton.elim i 0] at hi⟩
  guard := (m 0).freeJob_keys.symm
  temp := rfl
  install := fun base s r C => (m 0).freeJob_installable base s r K C
  closing := by
    intro T O hA R hull hDis hCard hLocal hJob
    obtain ⟨hp,hq⟩ := (m 0).freeJob_positive hJob
    rw [show (Finset.univ : Finset (Fin 1)) = {0} by decide,Finset.singleton_biUnion,
      Finset.image_singleton]
    exact (hLocal 0).bare hLong B hp.ne' hq.ne' K

end WindowBundle
end HarmoniousTrees.Compact
