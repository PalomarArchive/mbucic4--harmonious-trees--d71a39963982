module

public import HarmoniousTrees.Compact.BranchPlace
public import HarmoniousTrees.Compact.LightBranches
public import HarmoniousTrees.Compact.PacketSetup

@[expose] public section

/-! Prepare a selected sibling block on the actual tree and keep every
prepared vertex inside its retained branch union. -/

namespace HarmoniousTrees.Compact

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} {root : V}

theorem exists_branch_packet_setup (hT : T.IsTree)
    (upper : V) (roots : Finset {v : V // v ≠ root}) (hSize : roots.card = 8)
    (hCore : ∀ v ∈ roots, v.val ∈ skeletonVertices T)
    (hSib : ∀ v ∈ roots, (RootedOrientation.ofTree hT root).parent v = upper)
    (hull : Finset V)
    (hHull : ∀ v ∈ roots, (ParentDepth.ofTree hT root).descendantSet v.val ⊆ hull)
    (P : PartialRows (ParentDepth.ofTree hT root).parent root)
    (hUpper : upper ∈ P.used) (hp : P.value upper ≠ 0)
    (hFresh : ∀ v ∈ hull, v ∉ P.used) (reserve : Finset ℤ)
    {missing : ℤ} (hP : P.Balanced missing) :
    ∃ (Q : P.Patch) (F : FreePacket Q.apply),
      Q.restore = ∅ ∧ Q.newTemporary = ∅ ∧ Q.apply.Balanced missing ∧ F.temporary = ∅ ∧
      (∀ v ∈ Q.newRows.map Prod.fst, v ∈ hull) ∧
      (∀ v ∈ F.rows.map Prod.fst, v ∈ hull) ∧ F.spare ∈ hull ∧ F.spare ∉ Q.apply.used ∧
      (∀ a ∈ Q.newRows.map Prod.snd, a ∉ reserve) ∧
      (∀ a ∈ F.rows.map Prod.snd, a = 0 ∨ a = P.value upper ∨ a ∉ reserve) ∧
      ∃ X : ℤ, 0 < X ∧ X ≤ ((22*(11+((P.rows.map Prod.snd).toFinset ∪ reserve).card)+1 : ℕ):ℤ) ∧
        (∀ a ∈ Q.newRows.map Prod.snd, |a| ≤ 2*X+5*|P.value upper|) ∧
        F.rows.map Prod.snd = [0,P.value upper,X+2*P.value upper] := by
  let D := ParentDepth.ofTree hT root
  let O := RootedOrientation.ofTree hT root
  obtain ⟨place,hChild,hBelow⟩ := exists_branch_place hT O upper roots hSize hCore hSib
  have hParent : (fun v => if h : v ≠ root then O.parent ⟨v,h⟩ else root) = D.parent := by
    funext v
    by_cases h : v ≠ root <;> simp [D,ParentDepth.ofTree,O,h]
  let pl : SimulatedPlace D.parent upper :=
    ⟨place.children,place.below,fun i => by rw [← hParent]; exact place.child_parent i,
      fun i => by rw [← hParent]; exact place.below_parent i,place.children_injective,place.disjoint⟩
  have hPlChild (i : Fin 8) : ∃ v ∈ roots, pl.children i = v.val := hChild i
  have hChildIn (i : Fin 8) : pl.children i ∈ hull := by
    obtain ⟨v,hv,he⟩ := hPlChild i
    rw [he]
    exact hHull v hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,D.mem_segment.mpr
      ⟨0,Nat.zero_le _,rfl⟩⟩)
  have hBelowIn (i : Fin 8) : pl.below i ∈ hull := by
    obtain ⟨v,hv,he⟩ := hPlChild i
    apply hHull v hv
    have hPar : D.parent (pl.below i) = v.val := (pl.below_parent i).trans he
    have hNe : pl.below i ≠ root := hBelow i
    have hD : 0 < D.depth (pl.below i) := Nat.pos_of_ne_zero fun h => hNe (D.eq_root _ h)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,D.mem_segment.mpr
      ⟨1,hD,by simpa only [D.ancestor_succ,D.ancestor_zero] using hPar⟩⟩
  have hPre (i : Fin 11) : pl.preliminary i ∈ hull := by
    fin_cases i <;> simp [SimulatedPlace.preliminary,hChildIn,hBelowIn]
  have hFree (i : Fin 3) : pl.free i ∈ hull := by
    fin_cases i <;> simp [SimulatedPlace.free,hChildIn,hBelowIn]
  obtain ⟨Q,F,hRes,hTemp,hBal,hAssigned,hOffset,hHead,hSpare,hFT,hFK,hKeys,
    X,hX,hXBound,hPreVals,_,hBound,hOffsets⟩ :=
    exists_simulated_packet_setup P pl reserve hUpper (fun i => hFresh _ (hPre i))
      (fun i => hFresh _ (hFree i)) hp hP
  refine ⟨Q,F,hRes,hTemp,hBal,hFT,?_,?_,?_,?_,hAssigned,hOffset,X,hX,hXBound,hBound,hOffsets⟩
  · intro v hv
    rw [hKeys] at hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact hPre i
  · intro v hv
    rw [hFK] at hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact hFree i
  · rw [hSpare]
    exact hBelowIn _
  · rw [hSpare]
    intro hv
    rw [Q.used_append,hKeys,List.mem_append] at hv
    rcases hv with hv|hv
    · exact hFresh _ (hBelowIn _) hv
    · obtain ⟨i,hi⟩ := List.mem_ofFn.mp hv
      fin_cases i <;> simp [SimulatedPlace.preliminary] at hi
      all_goals first | exact pl.disjoint _ _ hi
                      | exact (by decide : (_ : Fin 8) ≠ 7) (pl.below_injective hi)

end HarmoniousTrees.Compact
