module

public import HarmoniousTrees.Compact.RunCoverage
public import HarmoniousTrees.Compact.WindowHull

@[expose] public section

/-! Lift the gap partition and the marked path coordinates from the
nonleaf skeleton to the ambient tree. -/

namespace HarmoniousTrees.Compact.ParentDepth

variable {V : Type*} [Fintype V] [DecidableEq V] (P : ParentDepth V)
  {core : Set V} [Fintype core] (hRoot : P.root ∈ core)
  (hClosed : ∀ v ∈ core, P.parent v ∈ core)
  {D H : Finset core} (A : RunAtlas (P.restrict core hRoot hClosed) D H)

def liftGap (g : TrunkGap (P.restrict core hRoot hClosed).parent) : TrunkGap P.parent where
  top := g.top.val
  bottom := g.bottom.val
  middle := g.middle.map Subtype.val
  chain := by
    have h : ((g.top :: g.middle ++ [g.bottom]).map Subtype.val).IsChain (fun a b => P.parent b = a) := by
      rw [List.isChain_map]
      exact g.chain.imp (fun {_ _} he => congrArg Subtype.val he)
    simpa using h
  nodup := g.nodup.map Subtype.val_injective
  long := by rw [List.length_map]; exact g.long

noncomputable def originalGap (i : A.GapIndex) := P.liftGap hRoot hClosed (A.gap i)

theorem originalGap_disjoint :
    Pairwise (fun i j => Disjoint (P.originalGap hRoot hClosed A i).middle.toFinset
      (P.originalGap hRoot hClosed A j).middle.toFinset) := by
  intro i j hne
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  obtain ⟨y,hy,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  have e : y = x := Subtype.ext he
  subst y
  exact Finset.disjoint_left.mp (A.gap_disjoint hne) (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)

theorem originalGap_inj :
    Function.Injective (fun i => (P.originalGap hRoot hClosed A i).bottom) :=
  fun _ _ he => A.gap_bottom_injective (Subtype.ext he)

noncomputable def atlasPath (s : A.selected) : PathPlace P.parent :=
  P.fullPathPlace hRoot hClosed A.split (A.valid s.property)

theorem atlasPath_pos (s : A.selected) {j : ℕ} (hj : j ≤ 24) :
    (P.atlasPath hRoot hClosed A s).atPos j =
      ((P.restrict core hRoot hClosed).ancestor (placeEnd s.val.2-j) s.val.1).val := by
  change ((P.restrict core hRoot hClosed).ancestor (placeEnd s.val.2-j%25) s.val.1).val = _
  rw [Nat.mod_eq_of_lt (show j < 25 by omega)]

theorem atlas_upper (s : A.selected) : (A.upper s.val).val =
    (P.atlasPath hRoot hClosed A s).atPos (A.slice s.val).first :=
  (P.atlasPath_pos hRoot hClosed A s ((A.slice s.val).lt.le.trans (A.slice s.val).bound)).symm

theorem atlas_lower (s : A.selected) : (A.lower s.val).val =
    (P.atlasPath hRoot hClosed A s).atPos (A.slice s.val).last :=
  (P.atlasPath_pos hRoot hClosed A s (A.slice s.val).bound).symm

theorem atlas_inside_iff (s : A.selected) (x : V) :
    x ∈ (A.inside s.val).image Subtype.val ↔
      ∃ j, (A.slice s.val).first < j ∧ j < (A.slice s.val).last ∧
        (P.atlasPath hRoot hClosed A s).atPos j = x := by
  let e := placeEnd s.val.2
  let l := (A.slice s.val).first
  let r := (A.slice s.val).last
  have hb : r ≤ 24 := (A.slice s.val).bound
  have he : 24 ≤ e := Nat.le_add_left _ _
  let Q := P.restrict core hRoot hClosed
  change x ∈ ((Finset.Ioo (e-r) (e-l)).image (fun i => Q.ancestor i s.val.1)).image Subtype.val ↔
    ∃ j, l < j ∧ j < r ∧ (P.atlasPath hRoot hClosed A s).atPos j = x
  constructor
  · intro hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨ha,hb'⟩ := Finset.mem_Ioo.mp hi
    refine ⟨e-i,by omega,by omega,?_⟩
    rw [P.atlasPath_pos hRoot hClosed A s (by omega)]
    change (Q.ancestor (e-(e-i)) s.val.1).val = _
    rw [show e-(e-i) = i by omega]
  · rintro ⟨j,hj,hj',rfl⟩
    rw [P.atlasPath_pos hRoot hClosed A s (by omega)]
    exact Finset.mem_image_of_mem Subtype.val (Finset.mem_image.mpr
      ⟨e-j,Finset.mem_Ioo.mpr ⟨by omega,by omega⟩,rfl⟩)

end HarmoniousTrees.Compact.ParentDepth
