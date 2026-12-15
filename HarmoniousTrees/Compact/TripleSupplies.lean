module

public import HarmoniousTrees.Compact.TripleLayer

@[expose] public section

/-! Allocate a disjoint reserve of direct hub leaves to each triple.
For a single hub the lists are empty and the scale clears denominators. -/

namespace HarmoniousTrees.Compact

variable {V J : Type*} [DecidableEq V] {parent : V → V} {root : V}

structure TripleSupplies (J : Type*) (P : PartialRows parent root) (target ambient : Finset V)
    (K : ℕ) (A B c : ℤ) where
  pos : J → List V
  neg : J → List V
  nodup : ∀ j, (pos j ++ neg j).Nodup
  subset : ∀ j, (pos j ++ neg j).toFinset ⊆ ambient \ target
  disjoint : Pairwise (fun i j => Disjoint (pos i ++ neg i).toFinset (pos j ++ neg j).toFinset)
  positive : ∀ j v, v ∈ pos j → parent v ∈ P.used ∧ P.value (parent v) = B
  negative : ∀ j v, v ∈ neg j → parent v ∈ P.used ∧ P.value (parent v) = -A
  plan : ∀ j, (c = 1 ∧ (∀ s d : ℤ, 0 ≤ d → Nonempty (IntervalPath A B s d)) ∧
    tripleSupply K A B ≤ (pos j).length ∧ (A = 0 ∨ tripleSupply K A B ≤ (neg j).length)) ∨
    (A = 0 ∧ B = 1 ∧ pos j = [] ∧ neg j = [] ∧ (K.factorial:ℤ) ∣ c)

namespace TripleSupplies

def single (J : Type*) (P : PartialRows parent root) (target : Finset V) (K : ℕ) :
    TripleSupplies J P target target K 0 1 (K.factorial:ℤ) where
  pos _ := []
  neg _ := []
  nodup := by simp
  subset := by simp
  disjoint := by intro i j _; simp
  positive := by simp
  negative := by simp
  plan := fun _ => Or.inr ⟨rfl,rfl,rfl,rfl,dvd_refl _⟩

theorem allocate_lists [Fintype J] (S : Finset V) (m : ℕ) (h : Fintype.card J*m ≤ S.card) :
    ∃ f : J → List V, (∀ j, (f j).Nodup ∧ (f j).length = m ∧ (f j).toFinset ⊆ S) ∧
      Pairwise (fun i j => Disjoint (f i).toFinset (f j).toFinset) := by
  classical
  obtain ⟨e⟩ : Nonempty ((J × Fin m) ↪ S) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  let f (j : J) := List.ofFn (fun i : Fin m => (e (j,i)).val)
  refine ⟨f,fun j => ⟨?_,by simp [f],?_⟩,?_⟩
  · apply List.pairwise_ofFn.mpr
    intro a b hab he
    exact hab.ne (congrArg Prod.snd (e.injective (Subtype.ext he)))
  · intro v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hv)
    exact (e (j,i)).property
  · intro a b hab
    apply Finset.disjoint_left.mpr
    intro v ha hb
    obtain ⟨i,he⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp ha)
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hb)
    exact hab (congrArg Prod.fst (e.injective (Subtype.ext (he.trans hj.symm))))

theorem with_hubs (J : Type*) [Fintype J] (P : PartialRows parent root) (target : Finset V)
    (K : ℕ) (A B : ℤ)
    (hInterval : ∀ s d : ℤ, 0 ≤ d → Nonempty (IntervalPath A B s d))
    (pos neg : Finset V) (hPos : ∀ v ∈ pos, parent v ∈ P.used ∧ P.value (parent v) = B)
    (hNeg : ∀ v ∈ neg, parent v ∈ P.used ∧ P.value (parent v) = -A)
    (hDis : Disjoint pos neg) (hAway : Disjoint (pos ∪ neg) target)
    (hp : Fintype.card J*tripleSupply K A B ≤ pos.card)
    (hn : A = 0 ∨ Fintype.card J*tripleSupply K A B ≤ neg.card) :
    Nonempty (TripleSupplies J P target (target ∪ (pos ∪ neg)) K A B 1) := by
  classical
  let m := if A = 0 then 0 else tripleSupply K A B
  have hm : Fintype.card J*m ≤ neg.card := by
    unfold m
    split
    · simp
    · exact hn.resolve_left ‹A ≠ 0›
  obtain ⟨f,hf,hF⟩ := allocate_lists pos _ hp
  obtain ⟨g,hg,hG⟩ := allocate_lists neg _ hm
  refine ⟨⟨f,g,?_,?_,?_,?_,?_,?_⟩⟩
  · intro j
    apply List.nodup_append.mpr
    refine ⟨(hf j).1,(hg j).1,?_⟩
    rintro v hv _ hw rfl
    exact Finset.disjoint_left.mp hDis ((hf j).2.2 (List.mem_toFinset.mpr hv))
      ((hg j).2.2 (List.mem_toFinset.mpr hw))
  · intro j
    rw [List.toFinset_append]
    have hh := Finset.union_subset_union (hf j).2.2 (hg j).2.2
    exact fun _ hv => Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (hh hv),
      Finset.disjoint_left.mp hAway (hh hv)⟩
  · intro i j hij
    rw [List.toFinset_append,List.toFinset_append,Finset.disjoint_union_left,
      Finset.disjoint_union_right,Finset.disjoint_union_right]
    exact ⟨⟨hF hij,Disjoint.mono (hf i).2.2 (hg j).2.2 hDis⟩,
      Disjoint.mono (hg i).2.2 (hf j).2.2 hDis.symm,hG hij⟩
  · exact fun j v hv => hPos v ((hf j).2.2 (List.mem_toFinset.mpr hv))
  · exact fun j v hv => hNeg v ((hg j).2.2 (List.mem_toFinset.mpr hv))
  · intro j
    refine Or.inl ⟨rfl,hInterval,(hf j).2.1.ge,?_⟩
    by_cases h : A = 0
    · exact Or.inl h
    · exact Or.inr (by rw [(hg j).2.1]; simp [m,h])

end TripleSupplies
end HarmoniousTrees.Compact
