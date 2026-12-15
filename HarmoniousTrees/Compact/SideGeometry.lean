module

public import HarmoniousTrees.Compact.IntervalPlaces
public import HarmoniousTrees.Compact.SideActivation
public import HarmoniousTrees.Compact.HeldForestOrder
public import HarmoniousTrees.Compact.SideForest

@[expose] public section

/-! Choose concrete three-edge side passages with all their first
internal vertices' children in the correct order. -/

namespace HarmoniousTrees.Compact.PathPlace.Side

variable {V : Type*} [Fintype V] [DecidableEq V] {parent : V → V} {P : PathPlace parent}

def childPool (S : P.Side) : Finset V :=
  Finset.univ.filter (fun v => parent v = P.atPos (S.second-1))

theorem second_mem_childPool (S : P.Side) : P.atPos S.second ∈ S.childPool :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,S.segment.2.1⟩

theorem childPool_pos (S : P.Side) : 0 < S.childPool.card :=
  Finset.card_pos.mpr ⟨_,S.second_mem_childPool⟩

noncomputable def childrenLast (S : P.Side) {c : ℕ} (hC : S.childPool.card = c) :
    Fin c ≃ S.childPool := by
  classical
  have hc : 0 < c := hC ▸ S.childPool_pos
  let e : Fin c ≃ S.childPool :=
    (Fintype.equivFinOfCardEq (show Fintype.card S.childPool = c by simpa using hC)).symm
  let j : Fin c := ⟨c-1,by omega⟩
  let z : S.childPool := ⟨P.atPos S.second,S.second_mem_childPool⟩
  exact (Equiv.swap j (e.symm z)).trans e

theorem childrenLast_last (S : P.Side) {c : ℕ} (hC : S.childPool.card = c) (hc : 0 < c) :
    (S.childrenLast hC ⟨c-1,by omega⟩).val = P.atPos S.second := by
  simp [childrenLast]

theorem childrenLast_parent (S : P.Side) {c : ℕ} (hC : S.childPool.card = c) (j : Fin c) :
    parent (S.childrenLast hC j).val = P.atPos (S.second-1) :=
  (Finset.mem_filter.mp (S.childrenLast hC j).property).2

variable (windows : Fin 3 → PathPlace parent) (S : ∀ i, (windows i).Side)

noncomputable def triple {c : ℕ} (hC : ∀ i, (S i).childPool.card = c) :
    SidePaths.Place parent c := by
  let child (i : Fin 3) (j : ℕ) : V :=
    if hj : j < c then ((S i).childrenLast (hC i) ⟨j,hj⟩).val
      else (windows i).atPos ((S i).second-1)
  have hc : 0 < c := hC 0 ▸ (S 0).childPool_pos
  refine ⟨fun i => (windows i).atPos ((S i).second-2),
    fun i => (windows i).atPos ((S i).second-1),child,
    fun i => (windows i).atPos ((S i).second+1),fun i => (S i).segment.1,?_,?_⟩
  · intro i j hj
    simpa [child,hj] using (S i).childrenLast_parent (hC i) ⟨j,hj⟩
  · intro i
    have h : c-1 < c := by omega
    simp only [child,dite_eq_left h,(S i).childrenLast_last (hC i) hc,(S i).segment.2.2]

theorem triple_children_injective {c : ℕ} (hC : ∀ i, (S i).childPool.card = c) (i : Fin 3) :
    Function.Injective (fun j : Fin c => (triple windows S hC).children i j) := by
  intro j k he
  have hh : ((S i).childrenLast (hC i) j).val = ((S i).childrenLast (hC i) k).val := by
    simpa [triple,j.isLt,k.isLt] using he
  exact ((S i).childrenLast (hC i)).injective (Subtype.ext hh)

theorem triple_children_onto {c : ℕ} (hC : ∀ i, (S i).childPool.card = c) (i : Fin 3)
    {v : V} (hv : parent v = (triple windows S hC).first i) :
    ∃ j : Fin c, (triple windows S hC).children i j = v := by
  let w : (S i).childPool := ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
  obtain ⟨j,hj⟩ := ((S i).childrenLast (hC i)).surjective w
  exact ⟨j,by simpa [triple,j.isLt,w] using congrArg Subtype.val hj⟩

theorem triple_keys_nodup {c : ℕ} (hC : ∀ i, (S i).childPool.card = c)
    (hNotSelf : ∀ i, parent ((triple windows S hC).first i) ≠ (triple windows S hC).first i)
    (hulls : Fin 3 → Finset V)
    (hSeparate : Pairwise (fun i j => Disjoint (hulls i) (hulls j)))
    (hFirst : ∀ i, (triple windows S hC).first i ∈ hulls i)
    (hChildren : ∀ i j, j < c → (triple windows S hC).children i j ∈ hulls i) :
    (triple windows S hC).newVertices.Nodup := by
  let Q := triple windows S hC
  let block (i : Fin 3) := Q.first i :: (List.range c).map (Q.children i)
  have hBlock (i : Fin 3) : (block i).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,?_⟩
    · intro h
      obtain ⟨j,hj,he⟩ := List.mem_map.mp h
      have hP := Q.children_parent i j (List.mem_range.mp hj)
      rw [he] at hP
      exact hNotSelf i hP
    · apply List.Nodup.map_on _ List.nodup_range
      intro j hj k hk he
      let a : Fin c := ⟨j,List.mem_range.mp hj⟩
      let b : Fin c := ⟨k,List.mem_range.mp hk⟩
      exact congrArg Fin.val (triple_children_injective windows S hC i (a₁ := a) (a₂ := b) he)
  have hBelongs (i : Fin 3) (v : V) (hv : v ∈ block i) : v ∈ hulls i := by
    rcases List.mem_cons.mp hv with rfl|hv
    · exact hFirst i
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      exact hChildren i j (List.mem_range.mp hj)
  have hCross {i j : Fin 3} (hij : i ≠ j) (a : V) (ha : a ∈ block i) (b : V) (hb : b ∈ block j) :
      a ≠ b := by
    rintro rfl
    exact Finset.disjoint_left.mp (hSeparate hij) (hBelongs i _ ha) (hBelongs j _ hb)
  change ((block 0 ++ block 1) ++ block 2).Nodup
  apply List.nodup_append.mpr
  refine ⟨List.nodup_append.mpr ⟨hBlock 0,hBlock 1,hCross (by decide)⟩,hBlock 2,?_⟩
  intro a ha b hb
  exact (List.mem_append.mp ha).elim (fun h => hCross (by decide : (0:Fin 3) ≠ 2) a h b hb)
    (fun h => hCross (by decide : (1:Fin 3) ≠ 2) a h b hb)

theorem triple_forest_nonempty {c : ℕ} (hC : ∀ i, (S i).childPool.card = c)
    (depth : ParentDepth V) (hParent : depth.parent = parent)
    (fixed : Finset V) (hRootFixed : depth.root ∈ fixed) (i : Fin 3)
    (hNotFixed : (S i).witness ∉ fixed)
    (hSecondNotFixed : (windows i).atPos (S i).second ∉ fixed)
    (hNotSeed : (S i).witness ∉ (triple windows S hC).seedKeys) :
    ∃ v, v ∈ depth.heldRegion fixed (triple windows S hC).seedKeys.toFinset ∧
      v ∉ (triple windows S hC).seedKeys := by
  let second := (windows i).atPos (S i).second
  let Q := triple windows S hC
  have hs : parent second = Q.first i := (S i).segment.2.1
  obtain ⟨j,hj⟩ := triple_children_onto windows S hC i hs
  have hS : second ∈ Q.seedKeys := by
    rw [← hj]
    exact List.mem_map.mpr ⟨(i,j),Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩
  have hPar : depth.parent (S i).witness = second := hParent.symm ▸ (S i).witness_parent
  have hDepth : 0 < depth.depth (S i).witness :=
    Nat.pos_of_ne_zero (fun hzero => hNotFixed ((depth.eq_root _ hzero).symm ▸ hRootFixed))
  exact ⟨(S i).witness,depth.parent_held_of_not_fixed hNotFixed hDepth
    (hPar.symm ▸ depth.held_not_fixed_start (List.mem_toFinset.mpr hS) hSecondNotFixed),hNotSeed⟩

end HarmoniousTrees.Compact.PathPlace.Side
