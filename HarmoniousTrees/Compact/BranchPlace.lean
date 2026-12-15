module

public import HarmoniousTrees.Compact.OrdinaryBranches
public import HarmoniousTrees.Compact.SimulatedGraph

@[expose] public section

/-! Eight retained sibling branches realize a simulated zero-child place. -/

namespace HarmoniousTrees.Compact

variable {V : Type*} [Fintype V] [DecidableEq V]
  {T : SimpleGraph V} {g : V}

theorem exists_branch_place (hT : T.IsTree) (O : RootedOrientation T g)
    (upper : V) (roots : Finset {v : V // v ≠ g}) (hSize : roots.card = 8)
    (hCore : ∀ v ∈ roots, v.val ∈ skeletonVertices T)
    (hSib : ∀ v ∈ roots, O.parent v = upper) :
    let parent : V → V := fun v => if h : v ≠ g then O.parent ⟨v,h⟩ else g
    ∃ place : SimulatedPlace parent upper,
      (∀ i, ∃ v ∈ roots, place.children i = v.val) ∧
      ∀ i, place.below i ≠ g := by
  classical
  let parent : V → V := fun v => if h : v ≠ g then O.parent ⟨v,h⟩ else g
  have hCard : Fintype.card roots = 8 := (Fintype.card_coe roots).trans hSize
  let e : Fin 8 ≃ roots := (finCongr hCard.symm).trans (Fintype.equivFin roots).symm
  let child (i : Fin 8) : {v : V // v ≠ g} := (e i).val
  have hChild (i : Fin 8) : child i ∈ roots := (e i).property
  have hExists (i : Fin 8) : ∃ u : {v : V // v ≠ g}, O.parent u = (child i).val :=
    ParentDepth.nonroot_nonleaf_has_child hT O (child i) (hCore _ (hChild i))
  let below (i : Fin 8) := (hExists i).choose
  have hBelow (i : Fin 8) : O.parent (below i) = (child i).val := (hExists i).choose_spec
  have hParent (v : {v : V // v ≠ g}) : parent v.val = O.parent v := by simp [parent,v.property]
  have hChildParent (i : Fin 8) : parent (child i).val = upper :=
    (hParent _).trans (hSib _ (hChild i))
  have hBelowParent (i : Fin 8) : parent (below i).val = (child i).val :=
    (hParent _).trans (hBelow i)
  have hDis (i j : Fin 8) : (child i).val ≠ (below j).val := by
    intro h
    have he : upper = (child j).val :=
      (hChildParent i).symm.trans ((congrArg parent h).trans (hBelowParent j))
    have hDepth := O.parentDistance (child j)
    rw [hSib _ (hChild j),he] at hDepth
    omega
  let place : SimulatedPlace parent upper :=
    ⟨fun i => (child i).val,fun i => (below i).val,hChildParent,hBelowParent,
      fun _ _ e' => e.injective (Subtype.ext (Subtype.ext e')),hDis⟩
  exact ⟨place,fun i => ⟨child i,hChild i,rfl⟩,fun i => (below i).property⟩

end HarmoniousTrees.Compact
