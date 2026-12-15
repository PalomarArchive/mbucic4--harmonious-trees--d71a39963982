module

public import HarmoniousTrees.Compact.GroupOwnership
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-! Form the opposite groups from the actual core vertices. Providers form one
class, ordinary paired vertices are split by bipartition, and selected parents
of exceptional vertices remain single. -/

namespace HarmoniousTrees.Compact

open GroupedRankPairs

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {hubs providers forced : Finset V} {q : V} {I : ℕ}

structure CoreRankPartition (G : SimpleGraph V) (hubs providers forced : Finset V) (q : V) (I : ℕ)
    (rank : {v : V // v ∉ hubs} ≃ Rank I) where
  classes : Option (Fin 2) → Finset ℕ
  exceptions : Finset ℕ
  grouped : GroupedRankPairs classes exceptions I
  classRange : ∀ i, classes i ⊆ Finset.Icc 1 I
  classDisjoint : ∀ {i j}, i ≠ j → Disjoint (classes i) (classes j)
  exceptDisjoint : ∀ i, Disjoint exceptions (classes i)
  independent : ∀ i, ∀ v w : {v : V // v ∉ hubs},
    (rank v).val ∈ classes i → (rank w).val ∈ classes i → ¬G.Adj v.val w.val
  providerClass : ∀ v : {v : V // v ∉ hubs}, (rank v).val ∈ classes none ↔ v.val ∈ providers
  forcedSingles : ∀ v : {v : V // v ∉ hubs}, (rank v).val ∈ exceptions ↔
    v.val ∉ providers ∧ (v.val = q ∨ v.val ∈ forced)
  exceptionCount : exceptions.card ≤ forced.card + 1

theorem exists_core_rank_partition (hForest : G.IsAcyclic) (rank : {v : V // v ∉ hubs} ≃ Rank I)
    (hProviders : ∀ u ∈ providers, ∀ v ∈ providers, ¬G.Adj u v) :
    Nonempty (CoreRankPartition G hubs providers forced q I rank) := by
  classical
  let colour := hForest.coloringTwo
  let category (v : V) : Option (Option (Fin 2)) :=
    if v ∈ providers then some none
    else if v = q ∨ v ∈ forced then none else some (some (colour v))
  let rankCategory (r : Rank I) := category (rank.symm r).val
  let ranksOf (a : Option (Option (Fin 2))) :=
    ((Finset.univ : Finset (Rank I)).filter fun r => rankCategory r = a).image Subtype.val
  let classes (i : Option (Fin 2)) := ranksOf (some i)
  let exceptions := ranksOf none
  have hMember (a : Option (Option (Fin 2))) (r : Rank I) : r.val ∈ ranksOf a ↔ rankCategory r = a := by
    constructor
    · intro h
      obtain ⟨s, hs, he⟩ := Finset.mem_image.mp h
      have hh : s = r := Subtype.ext he
      exact hh ▸ (Finset.mem_filter.mp hs).2
    · intro h
      exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
  have hRange (a : Option (Option (Fin 2))) : ranksOf a ⊆ Finset.Icc 1 I := by
    rintro _ h
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h
    exact r.property
  have hAtVertex (v : {v : V // v ∉ hubs}) (a : Option (Option (Fin 2))) :
      (rank v).val ∈ ranksOf a ↔ category v.val = a := by
    simpa [rankCategory] using hMember a (rank v)
  have hDisjoint {a b : Option (Option (Fin 2))} (hne : a ≠ b) : Disjoint (ranksOf a) (ranksOf b) := by
    apply Finset.disjoint_left.mpr
    intro r ha hb
    let i : Rank I := ⟨r, hRange _ ha⟩
    exact hne (((hMember a i).mp ha).symm.trans ((hMember b i).mp hb))
  have hPartition (r : ℕ) (hr : r ∈ Finset.Icc 1 I) : r ∈ exceptions ∨ ∃ i, r ∈ classes i := by
    let pos : Rank I := ⟨r, hr⟩
    cases he : rankCategory pos with
    | none => exact Or.inl ((hMember _ pos).mpr he)
    | some i => exact Or.inr ⟨i, (hMember _ pos).mpr he⟩
  obtain ⟨grouped⟩ := exists_grouped_rank_pairs classes exceptions I (fun i => hRange (some i)) (hRange none)
    (fun hne => hDisjoint (fun he => hne (Option.some.inj he)))
    (fun _ => hDisjoint (by simp)) hPartition
  have hProvidersClass (v : {v : V // v ∉ hubs}) : (rank v).val ∈ classes none ↔ v.val ∈ providers := by
    rw [show classes none = ranksOf (some none) from rfl, hAtVertex]
    by_cases hp : v.val ∈ providers <;> by_cases hf : v.val = q ∨ v.val ∈ forced <;> simp [category, hp, hf]
  have hSingles (v : {v : V // v ∉ hubs}) : (rank v).val ∈ exceptions ↔
      v.val ∉ providers ∧ (v.val = q ∨ v.val ∈ forced) := by
    rw [show exceptions = ranksOf none from rfl, hAtVertex]
    by_cases hp : v.val ∈ providers <;> by_cases hf : v.val = q ∨ v.val ∈ forced <;> simp [category, hp, hf]
  refine ⟨⟨classes, exceptions, grouped, (fun i => hRange (some i)),
    (fun hne => hDisjoint (fun he => hne (Option.some.inj he))),
    (fun _ => hDisjoint (by simp)), ?_, hProvidersClass, hSingles, ?_⟩⟩
  · intro i v w hv hw hadj
    cases i with
    | none => exact hProviders _ ((hProvidersClass _).mp hv) _ ((hProvidersClass _).mp hw) hadj
    | some c =>
      have hColour (u : {v : V // v ∉ hubs}) (hu : (rank u).val ∈ classes (some c)) : colour u.val = c := by
        have h : category u.val = some (some c) := (hAtVertex u _).mp hu
        by_cases hp : u.val ∈ providers <;> by_cases hf : u.val = q ∨ u.val ∈ forced <;> simp_all [category]
      exact colour.valid hadj ((hColour v hv).trans (hColour w hw).symm)
  · let into (r : exceptions) : ↥(insert q forced : Finset V) := by
      have hi : r.val ∈ Finset.Icc 1 I := hRange none r.property
      let v := rank.symm ⟨r.val, hi⟩
      have he : r.val = (rank v).val := by simp [v]
      have hv := (hSingles v).mp (he ▸ r.property)
      exact ⟨v.val, Finset.mem_insert.mpr hv.2⟩
    have hInto : Function.Injective into := by
      intro r s he
      let a : Rank I := ⟨r.val, hRange none r.property⟩
      let b : Rank I := ⟨s.val, hRange none s.property⟩
      have hVals : (rank.symm a).val = (rank.symm b).val :=
        congrArg (fun z : ↥(insert q forced : Finset V) => z.val) he
      have he' : a = b := rank.symm.injective (Subtype.ext hVals)
      exact Subtype.ext (congrArg (fun z : Rank I => z.val) he')
    exact (Finset.card_le_card_of_injective hInto).trans (Finset.card_insert_le _ _)

namespace CoreRankPartition

variable {rank : {v : V // v ∉ hubs} ≃ Rank I} (K : CoreRankPartition G hubs providers forced q I rank)

noncomputable def providerRankEquiv (hDisj : Disjoint hubs providers) : providers ≃ K.classes none where
  toFun v :=
    let h := fun h => Finset.disjoint_left.mp hDisj h v.property
    ⟨(rank ⟨v.val, h⟩).val, (K.providerClass ⟨v.val, h⟩).mpr v.property⟩
  invFun i :=
    let r : Rank I := ⟨i.val, K.classRange none i.property⟩
    let v := rank.symm r
    ⟨v.val, (K.providerClass v).mp (by simp [v, r])⟩
  left_inv v := by
    apply Subtype.ext
    let v' : {v : V // v ∉ hubs} := ⟨v.val, fun h => Finset.disjoint_left.mp hDisj h v.property⟩
    change (rank.symm (rank v')).val = v.val
    simp [v']
  right_inv i := by
    apply Subtype.ext
    let r : Rank I := ⟨i.val, K.classRange none i.property⟩
    change (rank (rank.symm r)).val = i.val
    simp [r]

theorem providerClass_card (hDisj : Disjoint hubs providers) : (K.classes none).card = providers.card :=
  (Finset.card_eq_of_equiv (K.providerRankEquiv hDisj)).symm

theorem providerPair_in_class (p : K.grouped.pairs) (hp : p.val.1 ∈ K.classes none) :
    p.val ∈ (K.grouped.classPairs none).pairs := by
  rcases (K.grouped.source p.val).mp p.property with ⟨i, hi⟩ | ⟨he, _⟩
  · have hRank := (K.grouped.classPairs i).first_mem p.val hi
    cases i with
    | none => exact hi
    | some c => exact (Finset.disjoint_left.mp (K.classDisjoint (show some c ≠ none by simp)) hRank hp).elim
  · exact (Finset.disjoint_left.mp (K.exceptDisjoint none) he hp).elim

theorem providerPair_second (hDisj : Disjoint hubs providers) (hEven : providers.card % 2 = 0)
    (p : K.grouped.pairs) (hp : p.val.1 ∈ K.classes none) : p.val.2 ∈ K.classes none :=
  (K.grouped.classPairs none).no_tail_when_even (by rwa [K.providerClass_card hDisj]) _ (K.providerPair_in_class p hp)

theorem exception_pair_tail (p : K.grouped.pairs) (hp : p.val.1 ∈ K.exceptions) : p.val.2 = I + 1 := by
  rcases (K.grouped.source p.val).mp p.property with ⟨i, hi⟩ | ⟨_, hTail⟩
  · exact (Finset.disjoint_left.mp (K.exceptDisjoint i) hp ((K.grouped.classPairs i).first_mem p.val hi)).elim
  · exact hTail

theorem owner_first_providerClass (r : Rank I) :
    (K.grouped.owner r).val.1 ∈ K.classes none ↔ r.val ∈ K.classes none := by
  let p := K.grouped.owner r
  have hOwner : p.val.1 = r.val ∨ p.val.2 = r.val := K.grouped.owner_contains r
  rcases (K.grouped.source p.val).mp p.property with ⟨i, hi⟩ | ⟨_, hTail⟩
  · have hFirst := (K.grouped.classPairs i).first_mem p.val hi
    have hRank : r.val ∈ K.classes i := by
      rcases hOwner with h | h
      · exact h ▸ hFirst
      · have h2 := (K.grouped.classPairs i).second_mem p.val hi
        have hn : p.val.2 ≠ I + 1 := by have := (Finset.mem_Icc.mp r.property).2; omega
        exact h ▸ h2.resolve_right hn
    cases i with
    | none => exact iff_of_true hFirst hRank
    | some c =>
      have hDisj := Finset.disjoint_left.mp (K.classDisjoint (show some c ≠ none by simp))
      exact iff_of_false (fun h => hDisj hFirst h) (fun h => hDisj hRank h)
  · have hr : p.val.1 = r.val := hOwner.resolve_right (by
      have := (Finset.mem_Icc.mp r.property).2; omega)
    rw [show (K.grouped.owner r).val.1 = r.val from hr]

theorem owner_first_eq_exception (r exceptional : Rank I) (h : exceptional.val ∈ K.exceptions) :
    (K.grouped.owner r).val.1 = exceptional.val ↔ r = exceptional := by
  have hTail : ∀ p : K.grouped.pairs, p.val.1 = exceptional.val → p.val.2 = I + 1 := by
    intro p hp
    rcases (K.grouped.source p.val).mp p.property with ⟨i, hi⟩ | ⟨_, he⟩
    · exact ((Finset.disjoint_left.mp (K.exceptDisjoint i)) (hp.symm ▸ h)
        ((K.grouped.classPairs i).first_mem p.val hi)).elim
    · exact he
  constructor
  · intro he
    have ht := hTail (K.grouped.owner r) he
    have hMax := (Finset.mem_Icc.mp r.property).2
    have hr := (K.grouped.owner_contains r).resolve_right (by omega)
    exact Subtype.ext (hr.symm.trans he)
  · intro he
    subst exceptional
    let p := K.grouped.owner r
    have hOwner : p.val.1 = r.val ∨ p.val.2 = r.val := K.grouped.owner_contains r
    rcases hOwner with he | he
    · exact he
    · rcases (K.grouped.source p.val).mp p.property with ⟨i, hi⟩ | ⟨_, hEnd⟩
      · have hSecond := (K.grouped.classPairs i).second_mem p.val hi
        have hMax := (Finset.mem_Icc.mp r.property).2
        have hn : p.val.2 ≠ I + 1 := by omega
        exact (Finset.disjoint_left.mp (K.exceptDisjoint i) h (he ▸ hSecond.resolve_right hn)).elim
      · have hMax := (Finset.mem_Icc.mp r.property).2
        omega

noncomputable def ordinaryPairs (qRank : Rank I) : Finset K.grouped.pairs :=
  K.grouped.pairs.attach.filter (fun p => p.val.1 ∉ K.classes none ∧ p.val.1 ≠ qRank.val)

theorem mem_ordinaryPairs (qRank : Rank I) (hQ : qRank.val ∈ K.exceptions) (r : Rank I) :
    K.grouped.owner r ∈ K.ordinaryPairs qRank ↔ r.val ∉ K.classes none ∧ r ≠ qRank := by
  simp only [ordinaryPairs, Finset.mem_filter, Finset.mem_attach, true_and, K.owner_first_providerClass r]
  exact and_congr_right (fun _ => not_congr (K.owner_first_eq_exception r qRank hQ))

end CoreRankPartition

end HarmoniousTrees.Compact
