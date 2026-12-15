module

public import HarmoniousTrees.Compact.DensePathFill
public import HarmoniousTrees.Compact.DensePathElimination

@[expose] public section

/-! Reinsert the exceptional six-edge paths, keeping both arrays injective. -/

open Finset
open scoped Classical

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {n : ℕ} [NeZero n]

theorem PathPairInj.mono {Z U : Finset (ZMod n)} (h : PathPairInj Z) (hs : U ⊆ Z) :
    PathPairInj U := by
  apply Set.InjOn.mono _ h
  intro x hx
  exact mem_product.mpr ⟨hs (mem_product.mp hx).1,mem_univ _⟩

theorem pathPairs_mono {Z U : Finset (ZMod n)} (hs : U ⊆ Z) :
    pathColourPairSet U 2 ⊆ pathColourPairSet Z 2 := by
  apply image_mono
  intro x hx
  exact mem_product.mpr ⟨hs (mem_product.mp hx).1,mem_univ _⟩

theorem PathPairInj.remove {Z U : Finset (ZMod n)} (h : PathPairInj Z) (hs : U ⊆ Z) :
    Disjoint (pathColourPairSet U 2) (pathColourPairSet (Z \ U) 2) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,he⟩ := mem_image.mp hy
  obtain ⟨hq₁,hq₂⟩ := mem_sdiff.mp (mem_product.mp hq).1
  have hp₁ := (mem_product.mp hp).1
  have eq : q=p := h (mem_product.mpr ⟨hq₁,mem_univ _⟩) (mem_product.mpr ⟨hs hp₁,mem_univ _⟩) he
  exact hq₂ (eq.symm ▸ hp₁)

theorem exceptional_colour_row (q : PathCharge n) (t : ZMod n)
    (hPair : PathPairInj {t,t+q.phase}) (hne : q.first ≠ q.last)
    (hd : Disjoint {q.first,q.last} (pathColourPairSet {t,t+q.phase} 2)) :
    let v := exceptionalPathColors q.first q.last t q.phase 2
    Function.Injective v ∧ ∀ j, v j ∈ ({q.first,q.last} : Finset _) ∪ pathColourPairSet {t,t+q.phase} 2 := by
  intro v
  have hPhase : t ≠ t+q.phase := by
    intro h
    have hZero : q.phase=0 := by simpa using h.symm
    exact q.phase_nontrivial (by rw [hZero,smul_zero])
  have hEq : univ.image v = ({q.first,q.last} : Finset _) ∪ pathColourPairSet {t,t+q.phase} 2 := by
    ext z
    simp only [mem_union,mem_insert,mem_singleton,mem_image,mem_univ,true_and,
      pathColourPairSet,Prod.exists,mem_product,and_true,Fin.exists_fin_succ,
      Fin.exists_fin_zero,Bool.exists_bool]
    simp [v,exceptionalPathColors,or_and_right,exists_or,eq_comm]
    <;> tauto
  have hCard := (path_colour_pair_set_card {t,t+q.phase} 2 hPair).1
  have hCount : (univ.image v).card=(univ : Finset (Fin 6)).card := by
    rw [hEq,card_union_of_disjoint hd,hCard]
    simp [hne,hPhase]
  refine ⟨fun i _ h => (card_image_iff.mp hCount) (mem_univ _) (mem_univ _) h,?_⟩
  intro j
  rw [← hEq]
  exact mem_image_of_mem v (mem_univ j)

def pathChargeColours (qs : List (PathCharge n)) : List (ZMod n) :=
  qs.flatMap (fun q => [q.first,q.last])

theorem PathRepairSequence.fill {qs : List (PathCharge n)} {S A : CyclicParts n}
    (seq : PathRepairSequence qs S A) (hPair : PathPairInj (S 2))
    (hN : (pathChargeColours qs).Nodup)
    (hD : Disjoint (pathChargeColours qs).toFinset (pathColourPairSet (S 2) 2))
    (base : Nonempty (DensePathFill (A 0) (A 1) (pathColourPairSet (A 2) 2))) :
    Nonempty (DensePathFill (S 0) (S 1) ((pathChargeColours qs).toFinset ∪ pathColourPairSet (S 2) 2)) := by
  induction seq with
  | done S => simpa [pathChargeColours] using base
  | take q tail S A x t hx ht hte hDistinct hInside rest ih =>
    let W := (pathChargeColours tail).toFinset
    let Z := ({t,t+q.phase} : Finset (ZMod n))
    let C := ({q.first,q.last} : Finset (ZMod n))
    have hZS : Z ⊆ S 2 := by
      intro z hz
      rcases mem_insert.mp hz with rfl | h
      · exact ht
      · exact (mem_singleton.mp h).symm ▸ hte
    have hEq : (pathChargeColours (q::tail)).toFinset = C ∪ W := by
      ext z
      simp [C,W,pathChargeColours,or_assoc]
    have hNN : (q.first ≠ q.last ∧ q.first ∉ W) ∧ q.last ∉ W ∧ (pathChargeColours tail).Nodup := by
      simpa [pathChargeColours,W] using hN
    rw [hEq] at hD ⊢
    obtain ⟨hCS,hWS⟩ := disjoint_union_left.mp hD
    have hCW : Disjoint C W := by
      simp [C,disjoint_insert_left,hNN.1.2,hNN.2.1]
    have hNew := pathPairs_mono hZS
    have hOld := pathPairs_mono (show S 2 \ Z ⊆ S 2 from sdiff_subset)
    have hRest : Disjoint W (pathColourPairSet (S 2 \ Z) 2) := hWS.mono_right hOld
    obtain ⟨g⟩ := ih (hPair.mono sdiff_subset) hNN.2.2 hRest base
    let y := exceptionalPathLabels x q.first t q.phase 2
    let f := fun z => if z=x then y else g.value z
    have hf : f x=y := ite_eq_left rfl
    have hg (z) (hz : z ≠ x) : f z=g.value z := ite_eq_right hz
    have hCol : pathSums f x = exceptionalPathColors q.first q.last t q.phase 2 := by
      funext j
      rw [pathSums,hf]
      apply exceptionalPath_edge_sum
      convert q.phase_eq using 1
      norm_num [nsmul_eq_mul]
    obtain ⟨hInj,hMem⟩ := exceptional_colour_row q t (hPair.mono hZS) hNN.1.1 (hCS.mono_right hNew)
    have hFresh : Disjoint (C ∪ pathColourPairSet Z 2) (W ∪ pathColourPairSet (S 2 \ Z) 2) :=
      disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hCW,hCS.mono_right hOld⟩,
        disjoint_union_right.mpr ⟨(hWS.mono_right hNew).symm,hPair.remove hZS⟩⟩
    have hIn : pathInner f x = exceptionalInterior x q.first t q.phase 2 := by
      funext j
      rw [pathInner,hf]
      rfl
    refine ⟨⟨f,?_,?_,?_,?_⟩⟩
    · intro z hz
      by_cases a : z=x
      · subst z; rw [hf]; rfl
      rw [hg z a]
      exact g.upper z (mem_erase.mpr ⟨a,hz⟩)
    · intro z hz
      by_cases a : z=x
      · subst z; rw [hf]; rfl
      rw [hg z a]
      exact g.lower z (mem_erase.mpr ⟨a,hz⟩)
    · apply PathRows.extend (x := x) g.inner sdiff_subset
      · intro z hz j; rw [pathInner,hg z hz]; rfl
      · rwa [hIn]
      · rw [hIn]; exact hInside
      · intro j
        rw [hIn]
        exact fun he => (mem_sdiff.mp he).2 (mem_image_of_mem _ (mem_univ j))
    · apply PathRows.extend (x := x) g.sums (union_subset_union subset_union_right hOld)
      · intro z hz j; rw [pathSums,hg z hz]; rfl
      · rwa [hCol]
      · intro j; rw [hCol]; exact union_subset_union subset_union_left hNew (hMem j)
      · intro j; rw [hCol]; exact disjoint_left.mp hFresh (hMem j)

end
end HarmoniousTrees.CompactDense
