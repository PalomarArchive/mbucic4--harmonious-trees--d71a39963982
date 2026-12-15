module

public import HarmoniousTrees.Compact.TrunkCase
public import HarmoniousTrees.Compact.SideHulls

@[expose] public section

/-! Lift the disjoint long windows of the dominant trunk to the
original tree, and retain a bounded side forest at enough windows. -/

namespace HarmoniousTrees.Compact.ParentDepth

variable {V : Type*} [Fintype V] [DecidableEq V] (P : ParentDepth V)
  {core : Set V} [Fintype core] (hRoot : P.root ∈ core)
  (hClosed : ∀ v ∈ core, P.parent v ∈ core)
  {D H : Finset core}

def fullWindow (s : core × ℕ) : Finset V :=
  ((P.restrict core hRoot hClosed).placeVertices s).image Subtype.val

noncomputable def fullPathPlace
    (hSplit : (P.restrict core hRoot hClosed).root ∈ (P.restrict core hRoot hClosed).splitVertices D H)
    {s : core × ℕ} (hs : s ∈ (P.restrict core hRoot hClosed).pathPlaces hSplit) : PathPlace P.parent := by
  let Q := (P.restrict core hRoot hClosed).concretePlace hSplit hs
  exact ⟨fun j => (Q.vertex j).val,fun _ _ he => Q.injective (Subtype.ext he),
    fun i => congrArg Subtype.val (Q.step i)⟩

theorem fullPathPlace_mem
    (hSplit : (P.restrict core hRoot hClosed).root ∈ (P.restrict core hRoot hClosed).splitVertices D H)
    {s : core × ℕ} (hs : s ∈ (P.restrict core hRoot hClosed).pathPlaces hSplit) (j : Fin 25) :
    (P.fullPathPlace hRoot hClosed hSplit hs).vertex j ∈ P.fullWindow hRoot hClosed s := by
  let Q := P.restrict core hRoot hClosed
  have he : (Q.concretePlace hSplit hs).vertex j ∈ Q.orderedPlace s := by
    exact List.mem_ofFn.mpr ⟨j,rfl⟩
  exact Finset.mem_image_of_mem _ (Q.orderedPlace_mem.mp he)

theorem fullWindow_pairwise
    (hSplit : (P.restrict core hRoot hClosed).root ∈ (P.restrict core hRoot hClosed).splitVertices D H)
    (hD : ∀ v ∈ D, 0 < (P.restrict core hRoot hClosed).depth v →
      (P.restrict core hRoot hClosed).parent v ∈ D) :
    ((P.restrict core hRoot hClosed).pathPlaces hSplit : Set (core × ℕ)).PairwiseDisjoint
      (P.fullWindow hRoot hClosed) := by
  intro a ha b hb he
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨y,hy,hEq⟩ := Finset.mem_image.mp hw
  have hf := (P.restrict core hRoot hClosed).place_disjoint_of_ne hSplit hD ha hb he
  exact Finset.disjoint_left.mp hf hx ((Subtype.ext hEq : y = x) ▸ hy)

theorem fullWindow_avoids_distinguished
    (hSplit : (P.restrict core hRoot hClosed).root ∈ (P.restrict core hRoot hClosed).splitVertices D H)
    {s : core × ℕ} (hs : s ∈ (P.restrict core hRoot hClosed).pathPlaces hSplit) :
    Disjoint (P.fullWindow hRoot hClosed s) (H.image Subtype.val) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hw
  have hY : x ∈ (P.restrict core hRoot hClosed).splitVertices D H :=
    Finset.mem_union_left _ (Finset.mem_union_left _ ((Subtype.ext he : y = x) ▸ hy))
  exact Finset.disjoint_left.mp ((P.restrict core hRoot hClosed).place_avoids_split hSplit hs) hx hY

theorem dominant_trunk_windows_in_original (H ends : Finset core)
    (hg : (P.restrict core hRoot hClosed).root ∈ H) (seed : ℕ)
    (hDistinguished : H.card ≤ seed)
    (hDom : ordinaryDepth*seed ≤ ((P.restrict core hRoot hClosed).trunk H ends).card)
    (hEnds : (ordinaryDepth+1)*ends.card ≤ ((P.restrict core hRoot hClosed).trunk H ends).card)
    (hLarge : 1000 ≤ ((P.restrict core hRoot hClosed).trunk H ends).card)
    (ambient : Finset V) (K : ℕ) :
    let Q := P.restrict core hRoot hClosed
    let D := Q.trunk H ends
    let hSplit : Q.root ∈ Q.splitVertices D H := Finset.mem_union_left _ (Finset.mem_union_left _ hg)
    let hD : P.root ∈ D.image Subtype.val :=
      Finset.mem_image_of_mem Subtype.val (Q.terminals_in_trunk (Finset.mem_union_left _ hg))
    (∀ s ∈ Q.pathPlaces hSplit, P.sideHull hD (P.fullWindow hRoot hClosed s) ⊆ ambient) →
    2*ambient.card ≤ (K+1)*(Q.pathPlaces hSplit).card →
    ∃ retained : Finset (core × ℕ), retained ⊆ Q.pathPlaces hSplit ∧
      D.card ≤ 400*retained.card ∧
      ordinaryDepth*(Q.fixedShort hSplit).card ≤ 300*D.card ∧
      (∀ s ∈ retained, (P.sideHull hD (P.fullWindow hRoot hClosed s)).card ≤ K) ∧
      (retained : Set (core × ℕ)).PairwiseDisjoint (P.fullWindow hRoot hClosed) := by
  intro Q D hSplit hD hAmbient hSize
  have hh : ∀ v ∈ D, 0 < Q.depth v → Q.parent v ∈ D := fun v hv hp => Q.trunk_parent hv hp
  have hDis := P.fullWindow_pairwise hRoot hClosed hSplit hh
  obtain ⟨retained,hRet,hHalf,hCap⟩ := P.bounded_side_hulls hD (Q.pathPlaces hSplit)
    (P.fullWindow hRoot hClosed) ambient K hDis hAmbient hSize
  obtain ⟨hFix,hNum⟩ := Q.trunk_case_budget H ends hg seed hDistinguished hDom hEnds hLarge
  change D.card ≤ 200*(Q.pathPlaces hSplit).card at hNum
  refine ⟨retained,hRet,by omega,hFix,hCap,?_⟩
  exact fun _ ha _ hb he => hDis (hRet ha) (hRet hb) he

end HarmoniousTrees.Compact.ParentDepth
