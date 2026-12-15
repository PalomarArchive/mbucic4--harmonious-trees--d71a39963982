module

public import HarmoniousTrees.Compact.DenseBefore
public import HarmoniousTrees.Compact.DenseCleanRuns
public import HarmoniousTrees.Compact.DenseHeldPair
public import HarmoniousTrees.Compact.DensePathState

@[expose] public section

/-! Order each run from its upper stub to its lower stub, with all levels increasing. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {T : SimpleGraph V} [DecidableRel T.Adj] {r : V} {M n : ℕ}
  {L : TreeLayers T r M}

namespace CleanRuns

variable (P : CleanRuns L I) (H : HeldPair T)

def path : I × Fin 7 ↪ V :=
  ⟨fun x => P.run (x.1,x.2.succ.castSucc),fun x y he => by
    have h := P.run.injective he
    have e : x.2.val+1 = y.2.val+1 := congrArg (fun t : I × Fin 9 => t.2.val) h
    exact Prod.ext (congrArg (fun p : I × Fin 9 => p.1) h) (Fin.ext (show x.2.val=y.2.val by omega))⟩

def head (i : I) := P.run (i,1)
def tail (i : I) := P.run (i,8)
def even (i : I) (j : Fin 4) := P.path (i,pathEvenIndex j)

def marks := univ.image P.head

theorem head_injective : Function.Injective P.head := fun _ _ h => congrArg Prod.fst (P.run.injective h)

theorem mark_card : P.marks.card = Fintype.card I := by
  rw [marks,card_image_of_injective _ P.head_injective,card_univ]

theorem mem_marks (i) : P.head i ∈ P.marks := mem_image_of_mem _ (mem_univ _)

theorem even_zero (i) : P.even i 0 = P.head i := rfl

theorem path_adj (i) (j : Fin 6) : T.Adj (P.path (i,j.castSucc)) (P.path (i,j.succ)) :=
  (L.adjacent _ _ (P.parent i j.succ.castSucc)).symm

theorem path_degree (i) (j : Fin 7) : T.degree (P.path (i,j)) = 2 := P.degree _ _

theorem path_free (i) (j : Fin 7) : P.path (i,j) ∉ L.core := P.clean _ _

theorem path_ne_root (i) (j : Fin 7) : P.path (i,j) ≠ r := fun he => P.path_free i j (he.symm ▸ L.root_mem)

theorem level_step (i) (j : Fin 8) :
    L.level (P.run (i,j.succ)) = L.level (P.run (i,j.castSucc)) + 1 :=
  L.succ _ _ (P.clean i _) (P.parent i j)

theorem increasing (i) : StrictMono (fun j : Fin 9 => L.level (P.run (i,j))) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro j
  exact (P.level_step i j).symm.le

theorem head_before_tail (i) : L.time P.marks (P.head i) < L.time P.marks (P.tail i) :=
  L.time_strict _ (P.increasing i (by decide : (1:Fin 9)<8))

theorem neighbours (i) (j : Fin 7) {x} (h : T.Adj (P.path (i,j)) x) :
    x = P.run (i,j.castSucc.castSucc) ∨ x = P.run (i,j.succ.succ) := by
  let u := P.run (i,j.castSucc.castSucc)
  let v := P.run (i,j.succ.succ)
  let B := T.neighborFinset (P.path (i,j))
  have ha : u ∈ B := (T.mem_neighborFinset _ _).mpr (L.adjacent _ _ (P.parent i j.castSucc))
  have hb : v ∈ B := (T.mem_neighborFinset _ _).mpr (L.adjacent _ _ (P.parent i j.succ)).symm
  have he : u ≠ v := by
    intro e
    have h' : j.val = j.val+1+1 := congrArg (fun z : I × Fin 9 => z.2.val) (P.run.injective e)
    omega
  have hEq : ({u,v} : Finset V) = B := by
    apply eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
    rw [show B = T.neighborFinset (P.path (i,j)) from rfl,T.card_neighborFinset_eq_degree,
      P.path_degree,card_insert_of_notMem (by simpa using he),card_singleton]
  have hx : x ∈ B := (T.mem_neighborFinset _ _).mpr h
  rw [← hEq,mem_insert,mem_singleton] at hx
  exact hx

theorem mark_bound (hM : 2 ≤ M) (x) : (P.marks.filter (T.Adj x)).card ≤ M := by
  by_cases hh : (P.marks.filter (T.Adj x)).Nonempty
  · obtain ⟨v,hv⟩ := hh
    obtain ⟨hm,ha⟩ := mem_filter.mp hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    have hx : T.degree x=2 := by
      rcases P.neighbours i 0 ha.symm with he|he <;> rw [he,P.degree]
    have hs : P.marks.filter (T.Adj x) ⊆ T.neighborFinset x :=
      fun _ h => (T.mem_neighborFinset _ _).mpr (mem_filter.mp h).2
    exact (card_le_card hs).trans (by rw [T.card_neighborFinset_eq_degree,hx]; exact hM)
  rw [not_nonempty_iff_eq_empty.mp hh,card_empty]
  exact Nat.zero_le _

end CleanRuns

end

end HarmoniousTrees.CompactDense
