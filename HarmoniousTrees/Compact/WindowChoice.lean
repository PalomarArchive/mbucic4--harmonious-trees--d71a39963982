module

public import HarmoniousTrees.Compact.WindowAllocation
public import HarmoniousTrees.Compact.PlaceSchedule

@[expose] public section

/-! From the unassigned windows take one sufficiently large class. A
bare path has class zero. Otherwise the class counts all children of
the first internal vertex of a selected short passage. -/

namespace HarmoniousTrees.Compact

variable {V A J : Type*} [Fintype V] [DecidableEq V] [DecidableEq A] [Fintype J]
  {D : ParentDepth V} {trunk : Finset V} {hg : D.root ∈ trunk} {sites : Finset A} {n s K : ℕ}

def PathPlace.Kind {parent : V → V} (P : PathPlace parent) (c : ℕ) : Prop :=
  (c = 0 ∧ Nonempty P.Bare) ∨ ∃ S : P.Side, S.childPool.card = c

theorem WindowSite.kind {P : PathPlace D.parent} (X : WindowSite D hg P)
    (h : (D.sideHull hg P.windowSites).card ≤ K) : ∃ c : Fin (K+1), P.Kind c.val := by
  rcases P.bare_or_side with B|hS
  · exact ⟨0,.inl ⟨rfl,B⟩⟩
  let S := Classical.choice hS
  have hSub : S.childPool ⊆ D.sideHull hg P.windowSites := by
    intro v hv
    exact X.child (S.second-1) (by have := S.upper_bound; omega) v (Finset.mem_filter.mp hv).2
  exact ⟨⟨S.childPool.card,Nat.lt_succ_of_le ((Finset.card_le_card hSub).trans h)⟩,.inr ⟨S,rfl⟩⟩

namespace ReservedPlaces

variable (R : ReservedPlaces sites n s)

def freeSite (a : R.remaining) : sites := ⟨a.val,((R.remaining_spec a.val).mp a.property).choose⟩

theorem freeSite_injective : Function.Injective R.freeSite := fun _ _ he =>
  Subtype.ext (congrArg (fun t : sites => t.val) he)

def combined {U : Type*} (e : U ↪ R.remaining) : (WindowSingles n s ⊕ U) ↪ sites := by
  let g : WindowSingles n s → sites := Sum.elim R.repairs R.last
  have hfree (a) : R.freeSite a ∉ Set.range R.repairs ∧ R.freeSite a ∉ Set.range R.last :=
    ((R.remaining_spec a.val).mp a.property).choose_spec
  have hDis (i a) : g i ≠ R.freeSite (e a) := by
    rcases i with i|i
    · exact fun h => (hfree _).1 ⟨i,h⟩
    · exact fun h => (hfree _).2 ⟨i,h⟩
  have hg : Function.Injective g := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (R.repairs.injective h)
    · exact (Set.disjoint_left.mp R.repairs_disjoint_last ⟨i,rfl⟩ ⟨j,h.symm⟩).elim
    · exact (Set.disjoint_left.mp R.repairs_disjoint_last ⟨j,rfl⟩ ⟨i,h⟩).elim
    · exact congrArg Sum.inr (R.last.injective h)
  refine ⟨Sum.elim g (R.freeSite ∘ e),?_⟩
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (hg h)
  · exact (hDis _ _ h).elim
  · exact (hDis _ _ h.symm).elim
  · exact congrArg Sum.inr (e.injective (R.freeSite_injective h))

theorem same_class (path : sites → PathPlace D.parent)
    (hKind : ∀ a, ∃ c : Fin (K+1), (path a).Kind c.val)
    (hSize : (K+1)*(Fintype.card J*3) ≤ R.remaining.card) :
    ∃ c : Fin (K+1), ∃ e : J × Fin 3 ↪ R.remaining,
      ∀ b, (path (R.freeSite (e b))).Kind c.val := by
  classical
  choose key hk using hKind
  let f (a : R.remaining) := key (R.freeSite a)
  let part (c) := Finset.univ.filter (fun a : R.remaining => f a = c)
  obtain ⟨c,_,hc⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (K+1)))
    (fun c => (part c).card) Finset.univ_nonempty
  have hCard : Fintype.card J*3 ≤ (part c).card := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < K+1)
    calc
      _ ≤ R.remaining.card := hSize
      _ = ∑ x, (part x).card := by
        simpa [part] using (Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ f).symm
      _ ≤ ∑ _x : Fin (K+1), (part c).card := Finset.sum_le_sum hc
      _ = _ := by simp
  obtain ⟨e⟩ : Nonempty ((J × Fin 3) ↪ part c) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hCard)
  refine ⟨c,⟨fun b => (e b).val,fun _ _ h => e.injective (Subtype.ext h)⟩,?_⟩
  intro b
  have he : key (R.freeSite (e b).val) = c := (Finset.mem_filter.mp (e b).property).2
  exact Eq.mp (congrArg (fun x : Fin (K+1) => (path (R.freeSite (e b).val)).Kind x.val) he)
    (hk (R.freeSite (e b).val))

end ReservedPlaces
end HarmoniousTrees.Compact
