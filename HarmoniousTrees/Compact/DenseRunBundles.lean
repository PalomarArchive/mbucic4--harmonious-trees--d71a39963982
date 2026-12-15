module

public import HarmoniousTrees.Compact.DenseRunRegion

@[expose] public section

/-! Group the three other even positions of each reserved path with its upper representative. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {T : SimpleGraph V} [DecidableRel T.Adj] {r : V} {M n : ℕ}
  {L : TreeLayers T r M}

namespace CleanRuns

variable (P : CleanRuns L I) (H : HeldPair T)

def bundle (v : V) :=
  if h : ∃ i, P.head i = v then univ.image (P.even h.choose) else {v}

def expand (U : Finset V) := U.biUnion P.bundle

theorem bundle_head (i) : P.bundle (P.head i) = univ.image (P.even i) := by
  have h : ∃ k, P.head k = P.head i := ⟨i,rfl⟩
  rw [bundle,dite_eq_left h,P.head_injective h.choose_spec]

theorem bundle_plain {v} (hv : v ∉ P.marks) : P.bundle v = {v} := by
  rw [bundle,dite_eq_right]
  exact fun ⟨i,hi⟩ => hv (hi ▸ P.mem_marks i)

theorem even_inj : Function.Injective (fun z : I × Fin 4 => P.even z.1 z.2) := by
  intro x y he
  have he' : (x.1,pathEvenIndex x.2) = (y.1,pathEvenIndex y.2) := P.path.injective he
  have eq : 2*x.2.val = 2*y.2.val := congrArg (fun p : I × Fin 7 => p.2.val) he'
  exact Prod.ext (congrArg (fun p : I × Fin 7 => p.1) he') (Fin.ext (by omega))

theorem bundle_self (v) : v ∈ P.bundle v := by
  by_cases h : v ∈ P.marks
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rw [P.bundle_head]
    exact mem_image.mpr ⟨0,mem_univ _,P.even_zero i⟩
  rw [P.bundle_plain h]
  exact mem_singleton_self _

theorem bundle_even (i j) : P.even i j ∈ P.bundle (P.head i) := by
  rw [P.bundle_head]
  exact mem_image_of_mem _ (mem_univ _)

theorem bundle_cases {v w} (hw : w ∈ P.bundle v) :
    w = v ∨ ∃ (i : I) (j : Fin 3), v = P.head i ∧ w = P.even i j.succ := by
  by_cases h : v ∈ P.marks
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rw [P.bundle_head] at hw
    obtain ⟨j,_,rfl⟩ := mem_image.mp hw
    induction j using Fin.cases with
    | zero => exact .inl (P.even_zero _)
    | succ j => exact .inr ⟨i,j,rfl,rfl⟩
  rw [P.bundle_plain h] at hw
  exact .inl (mem_singleton.mp hw)

theorem extra_out (i) (j : Fin 3) : P.even i j.succ ∉ P.region H := by
  change P.run (i,(pathEvenIndex j.succ).succ.castSucc) ∉ P.region H
  rw [P.region_iff]
  simp only [pathEvenIndex,Fin.val_castSucc,Fin.val_succ]
  omega

theorem owner {v w} (hv : v ∈ P.region H) (hw : w ∈ P.bundle v) (hw' : w ∈ P.region H) : w = v := by
  rcases P.bundle_cases hw with h|⟨i,j,_,rfl⟩
  · exact h
  exact (P.extra_out H i j hw').elim

theorem separate {u v} (hu : u ∈ P.region H) (hv : v ∈ P.region H) (hne : u ≠ v) :
    Disjoint (P.bundle u) (P.bundle v) := by
  apply disjoint_left.mpr
  intro w hw hw'
  rcases P.bundle_cases hw with rfl|⟨i,j,rfl,rfl⟩
  · exact hne (P.owner H hv hw' hu)
  rcases P.bundle_cases hw' with h|⟨k,l,rfl,h⟩
  · exact hne (P.owner H hu (h ▸ hw) hv).symm
  have he := P.even_inj (a₁ := (i,j.succ)) (a₂ := (k,l.succ)) h
  exact hne (congrArg P.head (congrArg Prod.fst he))

theorem expand_self (U) : U ⊆ P.expand U := fun v hv => mem_biUnion.mpr ⟨v,hv,P.bundle_self _⟩

theorem expand_mono {U W} (h : U ⊆ W) : P.expand U ⊆ P.expand W := by
  intro x hx
  obtain ⟨v,hv,hx⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨_,h hv,hx⟩

theorem expand_restrict {U} (h : U ⊆ P.region H) {v} (hv : v ∈ P.region H) :
    v ∈ P.expand U ↔ v ∈ U := by
  refine ⟨fun hx => ?_,fun hx => P.expand_self _ hx⟩
  obtain ⟨w,hw,hv'⟩ := mem_biUnion.mp hx
  exact (P.owner H (h hw) hv' hv).symm ▸ hw

theorem expand_free {U} (h : U ⊆ P.region H) {v} (hv : v ∈ P.expand U) : v ∉ H.keep := by
  obtain ⟨w,hw,hv⟩ := mem_biUnion.mp hv
  rcases P.bundle_cases hv with rfl|⟨i,j,_,rfl⟩
  · exact (mem_sdiff.mp (h hw)).2
  exact H.not_two (P.path_degree _ _)

theorem expand_clean {U} (h : Disjoint U P.marks) : P.expand U = U := by
  apply Subset.antisymm _ (P.expand_self _)
  intro v hv
  obtain ⟨w,hw,hv⟩ := mem_biUnion.mp hv
  rw [P.bundle_plain (disjoint_left.mp h hw),mem_singleton] at hv
  exact hv.symm ▸ hw

end CleanRuns

end

end HarmoniousTrees.CompactDense
