module

public import HarmoniousTrees.Compact.DenseRunSites

@[expose] public section

/-! The ordinary representatives exclude the two held leaves and six vertices per path. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {T : SimpleGraph V} [DecidableRel T.Adj] {r : V} {M n : ℕ}
  {L : TreeLayers T r M}

namespace CleanRuns

variable (P : CleanRuns L I) (H : HeldPair T)

def removed := univ.image (fun u : I × Fin 6 => P.path (u.1,u.2.succ))

def region := P.removedᶜ \ H.keep

theorem removed_card : P.removed.card = 6*Fintype.card I := by
  have h : Function.Injective (fun u : I × Fin 6 => P.path (u.1,u.2.succ)) := by
    intro x y he
    have he' := P.path.injective he
    exact Prod.ext (congrArg (fun z : I × Fin 7 => z.1) he')
      (Fin.succ_injective _ (congrArg (fun z : I × Fin 7 => z.2) he'))
  rw [removed,card_image_of_injective _ h,card_univ,Fintype.card_prod,Fintype.card_fin,mul_comm]

theorem region_card : (P.region H).card + 6*P.marks.card ≤ Fintype.card V := by
  have h : (P.region H).card ≤ P.removedᶜ.card := card_le_card sdiff_subset
  rw [P.mark_card,← P.removed_card]
  exact (Nat.add_le_add_right h _).trans_eq (card_compl_add_card _)

theorem removed_iff (i) (j : Fin 9) :
    P.run (i,j) ∈ P.removed ↔ 2 ≤ j.val ∧ j.val ≤ 7 := by
  constructor
  · intro h
    obtain ⟨⟨k,l⟩,_,he⟩ := mem_image.mp h
    have eq : l.val+1+1=j.val := congrArg (fun z : I × Fin 9 => z.2.val) (P.run.injective he)
    omega
  · intro h
    let l : Fin 6 := ⟨j.val-2,by omega⟩
    have he : l.succ.succ.castSucc = j := Fin.ext (by simp only [l,Fin.val_castSucc,Fin.val_succ]; omega)
    exact mem_image.mpr ⟨(i,l),mem_univ _,congrArg (fun k => P.run (i,k)) he⟩

theorem region_iff (i) (j : Fin 9) :
    P.run (i,j) ∈ P.region H ↔ j.val ≤ 1 ∨ j.val = 8 := by
  rw [region,mem_sdiff,mem_compl,P.removed_iff]
  rw [and_iff_left (H.not_two (P.degree i j))]
  omega

theorem head_mem (i) : P.head i ∈ P.region H := (P.region_iff H i 1).mpr (by decide)

theorem tail_mem (i) : P.tail i ∈ P.region H := (P.region_iff H i 8).mpr (by decide)

theorem marks_sub : P.marks ⊆ P.region H := by
  intro v hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  exact P.head_mem H i

theorem core_mem {v} (hv : v ∈ L.core) (h : v ∈ skeletonVertices T) : v ∈ P.region H := by
  refine mem_sdiff.mpr ⟨mem_compl.mpr ?_,H.not_held h⟩
  intro he
  obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp he
  exact P.path_free i j.succ hv

theorem root_mem (hr : r ∈ skeletonVertices T) : r ∈ P.region H := P.core_mem H L.root_mem hr

theorem parent_inside (hForce : H.forced ⊆ L.core) : H.a ∈ P.region H ∧ H.b ∈ P.region H :=
  ⟨P.core_mem H (hForce (mem_insert_self _ _)) H.left,
    P.core_mem H (hForce (mem_insert_of_mem (mem_singleton_self _))) H.right⟩

theorem waiting_ends (hM : 2 ≤ M) (F : Front L (P.region H) P.marks false) (i) :
    P.head i ∈ F.waiting ∧ P.tail i ∈ F.waiting := by
  have hFree (j : Fin 8) (hj : P.run (i,j.succ) ∈ P.region H) :
      P.run (i,j.succ) ∈ F.waiting := by
    apply mem_sdiff.mpr
    refine ⟨hj,?_⟩
    rw [Front.start,F.only rfl,union_empty]
    intro hh
    rcases mem_union.mp hh with hc|hs
    · exact P.clean i j.succ (mem_inter.mp hc).2
    obtain ⟨u,hu,hp⟩ := (mem_filter.mp (F.stars_sub hs)).2.2.2.2
    have eq := Option.some.inj (hp.symm.trans (P.parent i j))
    have hHigh := (mem_filter.mp (mem_inter.mp hu).1).2
    rw [eq,P.degree] at hHigh
    omega
  exact ⟨hFree 0 (P.head_mem H i),hFree 7 (P.tail_mem H i)⟩

end CleanRuns

end

end HarmoniousTrees.CompactDense
