module

public import HarmoniousTrees.Compact.WindowSideBundle

@[expose] public section

/-! The independent endpoints of repairs and the saved path may be
scheduled alongside all the closing groups. -/

namespace HarmoniousTrees.Compact

abbrev WindowSingles (n saved : ℕ) := (Fin n × Fin 2) ⊕ Fin saved
abbrev WindowIndex (n saved : ℕ) (J : Type*) (w : ℕ) := WindowSingles n saved ⊕ (J × Fin w)

namespace WindowIndex

variable {V J : Type*} [DecidableEq V] [Fintype V] [Fintype J]
  {D : ParentDepth V} {n s w K : ℕ}

def repairs : (Fin n × Fin 2) ↪ WindowIndex n s J w :=
  ⟨fun i => Sum.inl (.inl i),fun _ _ h => Sum.inl.inj (Sum.inl.inj h)⟩

noncomputable def hold : Finset (WindowIndex n s J w) := by
  classical
  exact Finset.univ.filter (· ∉ Set.range repairs)

theorem mem_hold (i : WindowIndex n s J w) : i ∈ hold ↔ i ∉ Set.range repairs := by
  classical
  simp [hold]

@[simp] theorem saved_mem (i : Fin s) : Sum.inl (.inr i) ∈ hold (n := n) (J := J) (w := w) := by
  rw [mem_hold]
  rintro ⟨a,h⟩
  cases h

@[simp] theorem closing_mem (j : J) (a : Fin w) :
    Sum.inr (j,a) ∈ hold (n := n) (s := s) := by
  rw [mem_hold]
  rintro ⟨b,h⟩
  cases h

theorem hold_iff {f : WindowIndex n s J w → Prop} :
    (∃ i ∈ hold, f i) ↔ (∃ a, f (.inl (.inr a))) ∨ ∃ j a, f (.inr (j,a)) := by
  constructor
  · rintro ⟨(i|⟨j,a⟩),h,hf⟩
    · rcases i with i|i
      · exact ((mem_hold _).mp h ⟨i,rfl⟩).elim
      · exact .inl ⟨i,hf⟩
    · exact .inr ⟨j,a,hf⟩
  · rintro (⟨i,hf⟩|⟨j,a,hf⟩)
    · exact ⟨_,saved_mem i,hf⟩
    · exact ⟨_,closing_mem j a,hf⟩

def owner : WindowIndex n s J w → WindowSingles n s ⊕ J := Sum.map id Prod.fst

set_option maxHeartbeats 800000 in
theorem jobs (m : WindowIndex n s J w → MarkedPath D.parent)
    (B : ∀ j, WindowBundle D (fun a => m (.inr (j,a))) K)
    (hDis : Pairwise (fun i j => Disjoint (m i).path.windowSites (m j).path.windowSites))
    (base : PartialRows D.parent D.root) (ambient : Finset V) (reserve : Finset ℤ)
    (C : ℤ) (hC : 0 ≤ C) :
    ∃ L : List (SetupJob D.parent D.root),
      L.Pairwise (fun A B => Disjoint A.keys B.guard) ∧
      (∀ v, (∃ job ∈ L, v ∈ job.keys) ↔ ∃ i, v ∈ (m i).endpoints) ∧
      (∀ job ∈ L, job.guard = job.keys ∧ job.temporary = job.keys) ∧
      (∀ job ∈ L, job.Installable base ambient reserve (endpointCost K ambient.card reserve.card C)) ∧
      ∀ R, (∀ job ∈ L, job.predicate R) →
        (∀ a : Fin s, 0 < R.value (m (.inl (.inr a))).upper ∧ 0 < R.value (m (.inl (.inr a))).lower) ∧
        ∀ j, (B j).job.predicate R := by
  classical
  let job : WindowSingles n s ⊕ J → SetupJob D.parent D.root :=
    Sum.elim (fun i => (m (.inl i)).freeJob) (fun j => (B j).job)
  let L := (Finset.univ : Finset (WindowSingles n s ⊕ J)).toList.map job
  have hL (j) : job j ∈ L := List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ _))
  have hG (j) : (job j).guard = (job j).keys ∧ (job j).temporary = (job j).keys := by
    rcases j with i|j
    · exact ⟨(m _).freeJob_keys.symm,rfl⟩
    · exact ⟨(B j).guard,(B j).temp⟩
  have hK (j) (v) : v ∈ (job j).keys ↔ ∃ i, owner i = j ∧ v ∈ (m i).endpoints := by
    rcases j with i|j
    · change v ∈ ((m (.inl i)).freeJob (root := D.root)).keys ↔ _
      rw [MarkedPath.freeJob_keys]
      constructor
      · exact fun hv => ⟨.inl i,rfl,hv⟩
      · rintro ⟨(a|a),he,hv⟩
        · have e : a = i := Sum.inl.inj he
          exact e ▸ hv
        · cases he
    · rw [show job (.inr j) = (B j).job from rfl,(B j).keys]
      constructor
      · rintro ⟨a,ha⟩
        exact ⟨.inr (j,a),rfl,ha⟩
      · rintro ⟨(a|⟨b,a⟩),he,hv⟩
        · cases he
        · have e : b = j := Sum.inr.inj he
          subst b
          exact ⟨a,hv⟩
  refine ⟨L,?_,?_,?_,?_,?_⟩
  · rw [List.pairwise_map]
    apply (Finset.univ : Finset (WindowSingles n s ⊕ J)).nodup_toList.imp
    intro a b h
    apply Finset.disjoint_left.mpr
    intro v ha hb
    rw [(hG b).1] at hb
    obtain ⟨i,hi,hv⟩ := (hK a v).mp ha
    obtain ⟨j,hj,hu⟩ := (hK b v).mp hb
    have hn : i ≠ j := fun e => h (hi.symm.trans ((congrArg owner e).trans hj))
    exact Finset.disjoint_left.mp (MarkedPath.cross hDis hn)
      (Finset.mem_union_left _ hv) (Finset.mem_union_left _ hu)
  · intro v
    constructor
    · rintro ⟨x,hx,hv⟩
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨i,_,hi⟩ := (hK _ _).mp hv
      exact ⟨i,hi⟩
    · rintro ⟨i,hi⟩
      exact ⟨_,hL (owner i),(hK _ _).mpr ⟨i,rfl,hi⟩⟩
  · intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact hG _
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    rcases i with i|j
    · exact (m (.inl i)).freeJob_installable base ambient reserve K C hC
    · exact (B j).install base ambient reserve C hC
  · intro R hR
    exact ⟨fun a => (m _).freeJob_positive (hR _ (hL (.inl (.inr a)))),
      fun j => hR _ (hL (.inr j))⟩

end WindowIndex
end HarmoniousTrees.Compact
