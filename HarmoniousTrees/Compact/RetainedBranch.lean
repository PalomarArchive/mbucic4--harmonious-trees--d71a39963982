module

public import HarmoniousTrees.Compact.BranchSetup
public import HarmoniousTrees.Compact.SimulatedSetupJob
public import HarmoniousTrees.Compact.HeldFree

@[expose] public section

/-! Give each retained sibling block one reusable graph descriptor. At a
nonzero parent it has the simulated packet, and at zero it can use its
last real branch directly. -/

namespace HarmoniousTrees.Compact

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} {g : V}

namespace ParentDepth

theorem mem_descendant_self (P : ParentDepth V) (v : V) : v ∈ P.descendantSet v :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,P.mem_segment.mpr ⟨0,Nat.zero_le _,rfl⟩⟩

end ParentDepth

structure RetainedBranch (P : ParentDepth V) where
  roots : Finset V
  site : V
  geometry : SimulatedPlace P.parent site
  roots_spec : ∀ i, geometry.children i ∈ roots
  below_nonroot : ∀ i, geometry.below i ≠ P.root
  children_nonroot : ∀ i, geometry.children i ≠ P.root

namespace RetainedBranch

variable {P : ParentDepth V} (B : RetainedBranch P)

noncomputable def hull : Finset V := B.roots.biUnion P.descendantSet

theorem child_mem_hull (i : Fin 8) : B.geometry.children i ∈ B.hull :=
  Finset.mem_biUnion.mpr ⟨_,B.roots_spec i,P.mem_descendant_self _⟩

theorem below_mem_hull (i : Fin 8) : B.geometry.below i ∈ B.hull := by
  have hD : 0 < P.depth (B.geometry.below i) := Nat.pos_of_ne_zero
    (fun h => B.below_nonroot i (P.eq_root _ h))
  exact Finset.mem_biUnion.mpr ⟨_,B.roots_spec i,P.descendant_mem_of_parent
    ((B.geometry.below_parent i).symm ▸ P.mem_descendant_self _) hD⟩

theorem preliminary_mem_hull (i : Fin 11) : B.geometry.preliminary i ∈ B.hull := by
  fin_cases i <;> simp [SimulatedPlace.preliminary,B.child_mem_hull,B.below_mem_hull]

theorem free_mem_hull (i : Fin 3) : B.geometry.free i ∈ B.hull := by
  fin_cases i <;> simp [SimulatedPlace.free,B.child_mem_hull,B.below_mem_hull]

theorem preliminary_ne_root (i : Fin 11) : B.geometry.preliminary i ≠ P.root := by
  fin_cases i <;> simp [SimulatedPlace.preliminary,B.children_nonroot,B.below_nonroot]

theorem setup_guard_subset (reserve : Finset ℤ) :
    (B.geometry.setupJob (root := P.root) reserve).guard ⊆ B.hull := by
  intro v hv
  change v ∈ (List.ofFn B.geometry.preliminary).toFinset ∪
    ((List.ofFn B.geometry.free).toFinset ∪ {B.geometry.below 7}) at hv
  rcases Finset.mem_union.mp hv with h|h
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp h)
    exact B.preliminary_mem_hull i
  · rcases Finset.mem_union.mp h with h|h
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp h)
      exact B.free_mem_hull i
    · exact (Finset.mem_singleton.mp h).symm ▸ B.below_mem_hull 7

theorem hull_card (K : ℕ) (hSize : B.roots.card ≤ 8) (hCap : ∀ v ∈ B.roots, (P.descendantSet v).card ≤ K) :
    B.hull.card ≤ 8*K := by
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ B.roots, K := Finset.sum_le_sum hCap
    _ = B.roots.card*K := by simp [Nat.mul_comm]
    _ ≤ 8*K := Nat.mul_le_mul_right _ hSize

theorem held_subset_hull (fixed : Finset V) {starts : Finset V} (hS : starts ⊆ B.hull) :
    P.heldRegion fixed starts ⊆ (B.hull : Set V) := by
  apply P.heldRegion_subset (fun v hv => hS hv)
  intro v hPos _ hv
  obtain ⟨w,hw,hp⟩ := Finset.mem_biUnion.mp hv
  exact Finset.mem_biUnion.mpr ⟨w,hw,P.descendant_mem_of_parent hp hPos⟩

theorem hull_disjoint {A B : RetainedBranch P} (hab : Disjoint A.roots B.roots)
    (hPair : ((A.roots ∪ B.roots : Finset V) : Set V).PairwiseDisjoint P.descendantSet) :
    Disjoint A.hull B.hull := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨a,ha,hv⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨b,hb,hw⟩ := Finset.mem_biUnion.mp hw
  have hNe : a ≠ b := fun e => Finset.disjoint_left.mp hab ha (e.symm ▸ hb)
  exact Finset.disjoint_left.mp (hPair (Finset.mem_union_left _ ha) (Finset.mem_union_right _ hb) hNe) hv hw

theorem exists_packet (rows : PartialRows P.parent P.root) (reserve : Finset ℤ)
    (hMode : B.site = P.root ∨ (B.geometry.setupJob (root := P.root) reserve).predicate rows)
    (hFree : ∀ i, B.geometry.free i ∉ rows.used) (hSpare : B.geometry.below 7 ∉ rows.used) :
    ∃ F : FreePacket rows,
      F.temporary = ∅ ∧ F.head = B.geometry.children 7 ∧ F.spare = B.geometry.below 7 ∧
      F.spare ∉ rows.used ∧ F.spare ∈ B.hull ∧
      (∀ v ∈ F.rows.map Prod.fst, v ∈ B.hull) ∧
      (∀ a ∈ F.rows.map Prod.snd, a ∈ rows.rows.map Prod.snd) ∧
      (∀ a ∈ F.rows.map Prod.snd, a = 0 ∨ a = rows.value B.site ∨ a ∉ reserve) := by
  by_cases h : B.site = P.root
  · let F := FreePacket.realAtRoot rows (B.geometry.children 7) (B.geometry.below 7)
      (hFree 0) (B.geometry.disjoint 7 7).symm (B.geometry.below_parent 7)
      ((B.geometry.child_parent 7).trans h)
    refine ⟨F,rfl,rfl,rfl,hSpare,B.below_mem_hull 7,?_,?_,?_⟩
    · intro v hv
      have he : v = B.geometry.children 7 := by simpa [F,FreePacket.realAtRoot,FreePacket.real] using hv
      exact he.symm ▸ B.child_mem_hull 7
    · intro a ha
      have he : a = 0 := by simpa [F,FreePacket.realAtRoot,FreePacket.real] using ha
      exact (he.trans rows.root_value.symm).symm ▸ rows.value_mem_rows rows.root_used
    · intro a ha
      exact Or.inl (by simpa [F,FreePacket.realAtRoot,FreePacket.real] using ha)
  · obtain ⟨hp,X,hReserve,hPre⟩ := hMode.resolve_left h
    have hOne := rows.value_nonzero_of_ne_root (hPre 1).1 (B.preliminary_ne_root 1)
    have hTwo := rows.value_nonzero_of_ne_root (hPre 2).1 (B.preliminary_ne_root 2)
    rw [(hPre 1).2,simulatedPrelim] at hOne
    rw [(hPre 2).2,simulatedPrelim] at hTwo
    let F := FreePacket.simulated rows B.geometry X hp (fun i => (hPre i).1) (fun i => (hPre i).2)
      hFree (rows.value_nonzero_of_ne_root hp h) hOne hTwo
    refine ⟨F,rfl,rfl,rfl,hSpare,B.below_mem_hull 7,?_,?_,?_⟩
    · intro v hv
      simp only [F,FreePacket.simulated,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl
      · exact B.child_mem_hull 7
      · exact B.below_mem_hull 1
      · exact B.below_mem_hull 6
    · intro a ha
      simp only [F,FreePacket.simulated,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl
      · exact rows.root_value ▸ rows.value_mem_rows rows.root_used
      · exact rows.value_mem_rows hp
      · have h := rows.value_mem_rows (hPre 2).1
        rw [(hPre 2).2,simulatedPrelim] at h
        exact h
    · intro a ha
      simp only [F,FreePacket.simulated,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hReserve)

end RetainedBranch

theorem exists_retained_branch (hT : T.IsTree) (roots : Finset V) (site : V)
    (hRoot : ∀ v ∈ roots, v ≠ g) (hCard : roots.card = 8)
    (hCore : ∀ v ∈ roots, v ∈ skeletonVertices T)
    (hSite : ∀ v ∈ roots, (ParentDepth.ofTree hT g).parent v = site) :
    ∃ B : RetainedBranch (ParentDepth.ofTree hT g), B.roots = roots ∧ B.site = site := by
  classical
  let P := ParentDepth.ofTree hT g
  let O := RootedOrientation.ofTree hT g
  let raw := roots.attach.map (show roots ↪ {v : V // v ≠ g} from
    ⟨fun v => ⟨v.val,hRoot v.val v.property⟩,fun v w h =>
      Subtype.ext (congrArg (fun a : {v : V // v ≠ g} => a.val) h)⟩)
  have hMember (v : {v : V // v ≠ g}) (hv : v ∈ raw) : v.val ∈ roots := by
    obtain ⟨w,_,he⟩ := Finset.mem_map.mp hv
    exact (congrArg Subtype.val he) ▸ w.property
  obtain ⟨S,hS,hBelow⟩ := exists_branch_place hT O site raw (by simp [raw,hCard])
    (fun v hv => hCore v.val (hMember v hv))
    (fun v hv => (ParentDepth.ofTree_parent_eq hT v.property).symm.trans (hSite _ (hMember v hv)))
  have hParent : (fun v => if h : v ≠ g then O.parent ⟨v,h⟩ else g) = P.parent := by
    funext v
    by_cases h : v ≠ g <;> simp [P,ParentDepth.ofTree,O,h]
  let pl : SimulatedPlace P.parent site :=
    ⟨S.children,S.below,fun j => by rw [← hParent]; exact S.child_parent j,
      fun j => by rw [← hParent]; exact S.below_parent j,S.children_injective,S.disjoint⟩
  have hKeys (j : Fin 8) : ∃ v ∈ raw, pl.children j = v.val := by
    simpa [pl,hParent] using hS j
  refine ⟨⟨roots,site,pl,?_,?_,?_⟩,rfl,rfl⟩
  · intro j
    obtain ⟨v,hv,he⟩ := hKeys j
    exact he.symm ▸ hMember v hv
  · intro j
    exact hBelow j
  · intro j
    obtain ⟨v,hv,he⟩ := hKeys j
    exact he.symm ▸ v.property

end HarmoniousTrees.Compact
