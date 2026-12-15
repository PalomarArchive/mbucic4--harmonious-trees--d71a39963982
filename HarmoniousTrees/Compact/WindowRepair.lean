module

public import HarmoniousTrees.Compact.WindowSetup
public import HarmoniousTrees.Compact.IndexedRepairs

@[expose] public section

/-! Apply all fixed-edge claims to disjoint pairs of long windows.
The remaining temporary rows consist of the unrepaired old rows, all
upper ends and just the lower ends that have been set aside. -/

namespace HarmoniousTrees.Compact

variable {V I : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base P : PartialRows parent root} {mark : I → MarkedPath parent}
  {S : FixedRepair.Requests base} {H : ℤ}

theorem MarkedPath.cross (hDis : Pairwise (fun i j =>
    Disjoint (mark i).path.windowSites (mark j).path.windowSites)) {i j : I} (he : i ≠ j) :
    Disjoint (mark i).span (mark j).span :=
  Disjoint.mono (mark i).span_subset (mark j).span_subset (hDis he)

theorem MarkedPath.lower_injective (hDis : Pairwise (fun i j =>
    Disjoint (mark i).path.windowSites (mark j).path.windowSites)) :
    Function.Injective (fun i => (mark i).lower) := by
  intro i j he
  change (mark i).lower = (mark j).lower at he
  by_contra h
  exact Finset.disjoint_left.mp (MarkedPath.cross hDis h) (mark i).lower_mem
    (he.symm ▸ (mark j).lower_mem)

theorem MarkedPath.upper_ne_any_lower (hDis : Pairwise (fun i j =>
    Disjoint (mark i).path.windowSites (mark j).path.windowSites)) (i j : I) :
    (mark i).upper ≠ (mark j).lower := by
  by_cases h : i = j
  · subst j; exact (mark i).upper_ne_lower
  intro he
  exact Finset.disjoint_left.mp (MarkedPath.cross hDis h) (mark i).upper_mem
    (he.symm ▸ (mark j).lower_mem)

namespace ReadyWindows

variable (R : ReadyWindows mark S P H)

include R in
set_option maxHeartbeats 1200000 in
theorem repair (pick : (Fin S.claims.length × Fin 2) ↪ I)
    (hLong : ∀ j, (mark (pick j)).slice = PathSlice.long)
    (hDis : Pairwise (fun i j => Disjoint (mark i).path.windowSites (mark j).path.windowSites))
    (hFresh : ∀ i v, v ∈ (mark i).span → v ∉ base.used)
    (ambient : Finset V) (hUse : ∀ v ∈ base.used, v ∈ ambient)
    (hInside : ∀ i, (mark i).span ⊆ ambient)
    (hA : ∀ A ∈ S.claims, |A.output| ≤ H ∧ |A.input| ≤ H) :
    ∃ Q : PartialRows parent root, RoundPiece.Keeps P Q ∧ Q.Balanced 0 ∧
      (∀ v, v ∈ Q.used ↔ v ∈ P.used ∨ ∃ i, v ∈ (mark (pick i)).inside) ∧
      (∀ v, v ∈ Q.temporary ↔ v ∈ P.temporary ∧
        (¬ ∃ A ∈ S.claims, v ∈ A.edges) ∧ ¬ ∃ i, (mark (pick i)).lower = v) ∧
      ∀ a ∈ Q.rows.map Prod.snd, |a| ≤ max H (windowRepairCost ambient.card S.reserve.card H) := by
  let claim (i : Fin S.claims.length) := FixedRepair.liftClaim (S.claims.get i) R.keeps R.temps
  let m (i : Fin S.claims.length) (a : Fin 2) := mark (pick (i,a))
  let task (i : Fin S.claims.length) := (claim i).windowTask (m i 0) (m i 1)
  have hKeys (i) : (task i).support.footprint = (m i 0).inside ∪ (m i 1).inside :=
    Finset.union_empty _
  have hUp (i a) : (m i a).upper ∈ P.used :=
    (R.endpoint (pick (i,a)) (by simp [MarkedPath.endpoints,m])).1
  have hLow (i a) : (m i a).lower ∈ P.used ∧ (m i a).lower ∈ P.temporary :=
    R.endpoint (pick (i,a)) (by simp [MarkedPath.endpoints,m])
  have hLoFree (i a) : (m i a).lower ∉ base.used :=
    hFresh _ _ (m i a).lower_mem
  have hCross (i j) : Disjoint (claim i).edges {(m j 0).lower,(m j 1).lower} := by
    apply Finset.disjoint_left.mpr
    intro v hv he
    have hu : v ∈ base.used := (base.temporary_used _ ((S.claims.get i).virtual hv)).1
    rcases Finset.mem_insert.mp he with he|he
    · exact hLoFree j 0 (he ▸ hu)
    · exact hLoFree j 1 (Finset.mem_singleton.mp he ▸ hu)
  have hInd ⦃i j⦄ (h : i < j) : (task i).support.Independent (task j).support := by
    have hPair (a b : Fin 2) : Disjoint (m i a).span (m j b).span :=
      MarkedPath.cross hDis (pick.injective.ne (fun he => h.ne (congrArg Prod.fst he)))
    have hi (a b) : Disjoint (m i a).inside (m j b).inside :=
      Disjoint.mono (m i a).inside_subset (m j b).inside_subset (hPair a b)
    have hl (a b) : (m i a).lower ≠ (m j b).lower := fun he =>
      Finset.disjoint_left.mp (hPair a b) (m i a).lower_mem (he.symm ▸ (m j b).lower_mem)
    constructor
    · rw [hKeys,hKeys,Finset.disjoint_union_left,Finset.disjoint_union_right,Finset.disjoint_union_right]
      exact ⟨⟨hi _ _,hi _ _⟩,hi _ _,hi _ _⟩
    · change Disjoint ((claim i).edges ∪ {(m i 0).lower,(m i 1).lower})
        ((claim j).edges ∪ {(m j 0).lower,(m j 1).lower})
      rw [Finset.disjoint_union_left,Finset.disjoint_union_right,Finset.disjoint_union_right]
      exact ⟨⟨S.edges_disjoint h,hCross i j⟩,(hCross j i).symm,by
        simp [hl 0 0,hl 0 1,hl 1 0,hl 1 1,Ne.symm (hl 0 0),Ne.symm (hl 0 1),
          Ne.symm (hl 1 0),Ne.symm (hl 1 1)]⟩
  have hReady (i) : (task i).support.Ready P := by
    refine ⟨?_,Finset.union_subset (claim i).virtual ?_⟩
    · rw [hKeys]
      intro v hv
      rcases Finset.mem_union.mp hv with hv|hv
      · exact R.inside_fresh hDis hFresh (pick (i,0)) hv
      · exact R.inside_fresh hDis hFresh (pick (i,1)) hv
    · exact Finset.insert_subset_iff.mpr ⟨(hLow i 0).2,Finset.singleton_subset_iff.mpr (hLow i 1).2⟩
  have hInstall (i) : (task i).Installable P ambient S.reserve
      (windowRepairCost ambient.card S.reserve.card H) 0 := by
    have hNe (a) : (m i a).upper ≠ root := fun he =>
      hFresh _ _ (m i a).upper_mem (he.symm ▸ base.root_used)
    exact (claim i).install_window (m i 0) (m i 1) (hLong _) (hLong _)
      (hDis (pick.injective.ne (fun he => (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd he))))
      (hCross i i) ⟨hUp _ _,hUp _ _⟩ ⟨hNe _,hNe _⟩ ⟨(hLow _ _).1,(hLow _ _).1⟩
      ambient S.reserve H R.bound (hA _ (List.get_mem S.claims i))
  have hP (v) (hv : v ∈ P.used) : v ∈ ambient := by
    rcases (R.used v).mp hv with hv|⟨i,hi⟩
    · exact hUse v hv
    · exact hInside i (Finset.mem_union_left _ hi)
  obtain ⟨Q,hKeep,hB,hUsed,hTmp,hBound⟩ := S.perform P ambient _ task R.balanced hP (fun _ => rfl)
    R.protect (fun _ => rfl) (fun i => by
      rw [hKeys]
      exact Finset.union_subset ((m i 0).inside_subset.trans (hInside _))
        ((m i 1).inside_subset.trans (hInside _))) hInd hReady hInstall
  refine ⟨Q,hKeep,hB,?_,?_,?_⟩
  · intro v
    rw [hUsed]
    apply or_congr_right
    constructor
    · rintro ⟨i,hv⟩
      exact (Finset.mem_union.mp hv).elim (fun h => ⟨(i,0),h⟩) (fun h => ⟨(i,1),h⟩)
    · rintro ⟨⟨i,a⟩,hv⟩
      refine ⟨i,?_⟩
      fin_cases a
      · exact Finset.mem_union_left _ hv
      · exact Finset.mem_union_right _ hv
  · intro v
    rw [hTmp]
    apply and_congr_right
    intro _
    constructor
    · intro h
      constructor
      · rintro ⟨a,ha,hv⟩
        obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
        exact h ⟨i,Finset.mem_union_left _ hv⟩
      · rintro ⟨⟨i,a⟩,rfl⟩
        apply h
        refine ⟨i,Finset.mem_union_right _ ?_⟩
        fin_cases a <;> simp [m]
    · rintro ⟨ha,hb⟩ ⟨i,hi⟩
      rcases Finset.mem_union.mp hi with h|h
      · exact ha ⟨_,List.get_mem S.claims i,h⟩
      · rcases Finset.mem_insert.mp h with h|h
        · exact hb ⟨(i,0),h.symm⟩
        · exact hb ⟨(i,1),(Finset.mem_singleton.mp h).symm⟩
  · intro a ha
    exact (hBound a ha).elim (fun h => le_max_of_le_left (R.bound a h)) le_max_of_le_right

end ReadyWindows
end HarmoniousTrees.Compact
