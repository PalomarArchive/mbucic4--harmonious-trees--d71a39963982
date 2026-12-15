module

public import HarmoniousTrees.Compact.DenseRunBundles
public import HarmoniousTrees.Compact.DensePathLanes

@[expose] public section

/-! Offsets for the four even positions, with zero offset on ordinary representatives. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {T : SimpleGraph V} [DecidableRel T.Adj] {r : V} {M n : ℕ}
  {L : TreeLayers T r M}

namespace CleanRuns

variable (P : CleanRuns L I) (H : HeldPair T)

variable [NeZero n]

def rel (j : Fin 4) : ZMod n := j.val • (2:ZMod n)

def offset (P : CleanRuns L I) (n : ℕ) [NeZero n] : V → ZMod n :=
  Function.extend (fun z : I × Fin 4 => P.even z.1 z.2)
    (fun z => rel z.2) (fun _ => 0)

theorem rel_steps : univ.image (rel (n := n)) = densePathLabelSteps := by
  ext z
  simp only [mem_image,mem_univ,true_and,densePathLabelSteps,mem_insert,mem_singleton]
  constructor
  · rintro ⟨j,rfl⟩
    fin_cases j <;> norm_num [rel,nsmul_eq_mul]
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,by simp [rel]⟩
    · exact ⟨1,by norm_num [rel]⟩
    · exact ⟨2,by norm_num [rel,nsmul_eq_mul]⟩
    · exact ⟨3,by norm_num [rel,nsmul_eq_mul]⟩

theorem rel_inj (hn : 6 < n) : Function.Injective (rel (n := n)) := by
  have he (j : Fin 4) : (rel (n := n) j).val = j.val*2 := by
    rw [rel,nsmul_eq_mul,← Nat.cast_ofNat (n := 2),← Nat.cast_mul,ZMod.val_natCast_of_lt (show j.val*2 < n by omega)]
  intro j k h
  have hh := congrArg ZMod.val h
  rw [he,he] at hh
  exact Fin.ext (by omega)

theorem offset_even (i j) : P.offset n (P.even i j) = rel j :=
  P.even_inj.extend_apply (fun z : I × Fin 4 => rel (n := n) z.2) (fun _ => 0) (i,j)

theorem offset_rep {v} (hv : v ∈ P.region H) : P.offset n v = 0 := by
  by_cases h : ∃ z : I × Fin 4, P.even z.1 z.2 = v
  · obtain ⟨⟨i,j⟩,rfl⟩ := h
    change P.offset n (P.even i j) = 0
    rw [P.offset_even]
    induction j using Fin.cases with
    | zero => simp [rel]
    | succ j => exact (P.extra_out H i j hv).elim
  exact Function.extend_apply' _ _ _ h

theorem bundle_steps {v} (hv : v ∈ P.region H) {c : Bool} (hc : c=true ↔ v ∈ P.marks) :
    (P.bundle v).image (P.offset n) = laneSteps c := by
  cases c
  · rw [P.bundle_plain (fun h => Bool.noConfusion (hc.mpr h)),image_singleton,P.offset_rep H hv]
    rfl
  · obtain ⟨i,_,rfl⟩ := mem_image.mp (hc.mp rfl)
    rw [P.bundle_head,image_image]
    have he : (P.offset n) ∘ (P.even i) = rel := funext (P.offset_even i)
    rw [he,rel_steps]
    rfl

theorem bundle_offset_inj (hn : 6 < n) (v : V) :
    Set.InjOn (P.offset n) (P.bundle v) := by
  by_cases h : v ∈ P.marks
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rw [P.bundle_head]
    intro x hx y hy he
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hy
    rw [P.offset_even,P.offset_even] at he
    rw [rel_inj hn he]
  rw [P.bundle_plain h]
  simp

end CleanRuns

end

end HarmoniousTrees.CompactDense
