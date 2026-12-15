module

public import HarmoniousTrees.Compact.ForestCut

@[expose] public section

/-! Pack bounded paths inside the degree-two runs of a rooted tree. -/

open Finset
open scoped Classical

namespace HarmoniousTrees.Compact.ParentDepth

variable {V : Type*} [Fintype V] [DecidableEq V] (P : ParentDepth V)

private theorem eq_of_good_ancestor (good : Finset V)
    (hChild : ∀ u ∈ good, ∀ v ∈ good, ∀ w ∈ good,
      P.parent v=u → P.parent w=u → v=w) :
    ∀ k v w, (∀ j ≤ k, P.ancestor j v ∈ good) → (∀ j ≤ k, P.ancestor j w ∈ good) →
      P.ancestor k v=P.ancestor k w → v=w := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro v w hv hw he
    have hParents : P.parent v=P.parent w := by
      apply ih (P.parent v) (P.parent w)
      · intro j hj
        rw [P.ancestor_parent]
        exact hv (j+1) (by omega)
      · intro j hj
        rw [P.ancestor_parent]
        exact hw (j+1) (by omega)
      · rw [P.ancestor_parent,P.ancestor_parent]
        exact he
    apply hChild (P.parent v) _ v _ w _ rfl hParents.symm
    · change P.ancestor 1 v ∈ good
      exact hv 1 (by omega)
    · exact hv 0 (by omega)
    · exact hw 0 (by omega)

private theorem maximal_good_segments (good : Finset V) (B : ℕ) :
    ∃ ends : Finset V, P.admissibleEnds B ends ∧
      (∀ v ∈ ends, P.segment B v ⊆ good) ∧
      ∀ v, B ≤ P.depth v → P.segment B v ⊆ good →
        ∃ u ∈ ends, ∃ w ∈ P.segment B v, w ∈ P.segment B u := by
  let families := (univ : Finset (Finset V)).filter fun E =>
    P.admissibleEnds B E ∧ ∀ u ∈ E, P.segment B u ⊆ good
  have hEmpty : ∅ ∈ families := by
    refine mem_filter.mpr ⟨mem_univ _,⟨fun _ h => (notMem_empty _ h).elim,?_⟩,?_⟩
    · exact fun _ h => (notMem_empty _ h).elim
    · exact fun _ h => (notMem_empty _ h).elim
  obtain ⟨ends,hEnds,hMax⟩ := exists_mem_eq_sup families ⟨∅,hEmpty⟩ card
  obtain ⟨hAd,hGood⟩ := (mem_filter.mp hEnds).2
  refine ⟨ends,hAd,hGood,?_⟩
  intro v hv hV
  by_cases hMem : v ∈ ends
  · exact ⟨v,hMem,v,P.mem_segment.mpr ⟨0,by omega,rfl⟩,P.mem_segment.mpr ⟨0,by omega,rfl⟩⟩
  by_contra! hMiss
  have hDis (u : V) (hu : u ∈ ends) : Disjoint (P.segment B v) (P.segment B u) :=
    disjoint_left.mpr fun w hw => hMiss u hu w hw
  have hPlus : insert v ends ∈ families := by
    refine mem_filter.mpr ⟨mem_univ _,⟨?_,?_⟩,?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact hv
      · exact hAd.1 u hu
    · intro u hu w hw hNe
      rcases mem_insert.mp hu with he | hu'
      · rcases mem_insert.mp hw with he' | hw'
        · exact (hNe (he.trans he'.symm)).elim
        · rw [he]
          exact hDis _ hw'
      · rcases mem_insert.mp hw with he | hw'
        · rw [he]
          exact (hDis _ hu').symm
        · exact hAd.2 _ hu' _ hw' hNe
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact hV
      · exact hGood _ hu
  have hLe := le_sup (f := card) hPlus
  rw [hMax,card_insert_of_notMem hMem] at hLe
  omega

theorem pack_good_segments (good : Finset V) (B : ℕ) (hRoot : P.root ∉ good)
    (hChild : ∀ u ∈ good, ∀ v ∈ good, ∀ w ∈ good,
      P.parent v=u → P.parent w=u → v=w) :
    let boundary := good.filter fun v => P.parent v ∉ good
    ∃ ends : Finset V, P.admissibleEnds B ends ∧ (∀ v ∈ ends, P.segment B v ⊆ good) ∧
      good.card ≤ (boundary.card+ends.card*(B+1))*(B+1) := by
  intro boundary
  obtain ⟨ends,hAd,hGood,hMax⟩ := P.maximal_good_segments good B
  let hit := boundary ∪ ends.biUnion (P.segment B)
  have hCert (v : V) (hv : v ∈ good) :
      ∃ k ≤ B, (∀ j ≤ k, P.ancestor j v ∈ good) ∧ P.ancestor k v ∈ hit := by
    by_cases hAll : ∀ j ≤ B, P.ancestor j v ∈ good
    · have hDepth : B ≤ P.depth v := by
        by_contra! hLt
        exact hRoot (P.ancestor_root v ▸ hAll (P.depth v) hLt.le)
      have hSub : P.segment B v ⊆ good := by
        intro u hu
        obtain ⟨k,hk,rfl⟩ := P.mem_segment.mp hu
        exact hAll k hk
      obtain ⟨u,hu,w,hw,hw'⟩ := hMax v hDepth hSub
      obtain ⟨k,hk,rfl⟩ := P.mem_segment.mp hw
      exact ⟨k,hk,fun j hj => hAll j (hj.trans hk),mem_union_right _ (mem_biUnion.mpr ⟨u,hu,hw'⟩)⟩
    · push Not at hAll
      obtain ⟨j,hj,hBad⟩ := hAll
      have hSome : ∃ j, P.ancestor j v ∉ good := ⟨j,hBad⟩
      let i := Nat.find hSome
      have hI : i ≤ B := (Nat.find_min' hSome hBad).trans hj
      have hBadI : P.ancestor i v ∉ good := Nat.find_spec hSome
      have hPos : 0 < i := by
        by_contra! h
        have hi : i=0 := by omega
        exact hBadI (by rw [hi,P.ancestor_zero]; exact hv)
      let k := i-1
      have hStep : k+1=i := by dsimp only [k]; omega
      have hK : k < i := by omega
      have hBefore (j : ℕ) (hj : j ≤ k) : P.ancestor j v ∈ good := by
        by_contra h
        exact Nat.find_min hSome (hj.trans_lt hK) h
      have hPar : P.parent (P.ancestor k v) ∉ good := by
        rw [← P.ancestor_succ,hStep]
        exact hBadI
      exact ⟨k,by omega,hBefore,mem_union_left _ (mem_filter.mpr ⟨hBefore k le_rfl,hPar⟩)⟩
  let code : good → hit × Fin (B+1) := fun v =>
    (⟨P.ancestor (hCert v v.property).choose v,(hCert v v.property).choose_spec.2.2⟩,
      ⟨(hCert v v.property).choose,Nat.lt_succ_of_le (hCert v v.property).choose_spec.1⟩)
  have hCode : Function.Injective code := by
    intro v w he
    have hk : (hCert v v.property).choose=(hCert w w.property).choose :=
      congrArg (fun q : hit × Fin (B+1) => q.2.val) he
    have hAnc : P.ancestor (hCert v v.property).choose v=P.ancestor (hCert v v.property).choose w := by
      rw [hk]
      have h := congrArg (fun q : hit × Fin (B+1) => q.1.val) he
      change P.ancestor (hCert v v.property).choose ↑v = P.ancestor (hCert w w.property).choose ↑w at h
      rw [hk] at h
      exact h
    apply Subtype.ext
    apply P.eq_of_good_ancestor good hChild _ _ _ (hCert v v.property).choose_spec.2.1 _ hAnc
    rw [hk]
    exact (hCert w w.property).choose_spec.2.1
  have hCount := Fintype.card_le_of_injective code hCode
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] at hCount
  have hHit : hit.card ≤ boundary.card+ends.card*(B+1) := by
    refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    calc
      _ ≤ ∑ u ∈ ends, (P.segment B u).card := card_biUnion_le
      _ = _ := by
        rw [sum_congr rfl (fun u hu => P.segment_card (hAd.1 u hu)),sum_const,nsmul_eq_mul]
        rfl
  exact ⟨ends,hAd,hGood,hCount.trans (Nat.mul_le_mul_right _ hHit)⟩

end HarmoniousTrees.Compact.ParentDepth
