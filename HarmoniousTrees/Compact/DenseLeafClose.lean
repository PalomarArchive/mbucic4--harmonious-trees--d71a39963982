module

public import HarmoniousTrees.Compact.ExactSumSample
public import HarmoniousTrees.Compact.DenseLeafFinish
public import HarmoniousTrees.MissingColour

@[expose] public section

/-! Close the dense leaf case from its partly labelled tree and robust sample. -/

open Finset
open scoped BigOperators Classical symmDiff

namespace HarmoniousTrees.CompactDense

open DenseExact HallPaige

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} [NeZero n]

def leafCoreGraph (G : SimpleGraph V) (pending : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∉ pending ∧ v ∉ pending
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (pending : Finset V) :
    DecidableRel (leafCoreGraph G pending).Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

def denseLeafClosingParts (G : SimpleGraph V) [DecidableRel G.Adj] (pending : Finset V)
    (parent : pending → ↑(pendingᶜ : Finset V)) (f : V → ZMod n) : CyclicParts n :=
  ![univ.image (fun x : pending => f (parent x)), univ \ (pendingᶜ : Finset V).image f,
    univ.erase (reservedColour G pendingᶜ 1 f) \ (leafCoreGraph G pending).edgeFinset.image (edgeSum f)]

theorem rainbow_from_robust_leaf_sample (G : SimpleGraph V) [DecidableRel G.Adj] (hTree : G.IsTree)
    (hN : Fintype.card V=n) (pending : Finset V) (parent : pending → ↑(pendingᶜ : Finset V))
    (hParent : Function.Injective parent) (hLeaf : ∀ v : pending, IsLeafAt G v.val (parent v).val)
    (f : V → ZMod n) (hLabel : Set.InjOn f ((pendingᶜ : Finset V) : Set V))
    (hCore : HasDistinctEdgeSums (leafCoreGraph G pending) f)
    (hReserve : reservedColour G pendingᶜ 1 f ∉ (leafCoreGraph G pending).edgeFinset.image (edgeSum f))
    (hRoots : ∃ r ∈ (pendingᶜ : Finset V), f r=0)
    (hMarks : ∀ v : pending, f (parent v) ≠ 0)
    (raw : CyclicParts n) (b : ℝ) (hExact : DenseExactSampleGood (flipThird raw) b)
    (hClose : ∀ i, (denseLeafClosingParts G pending parent f i).card = pending.card →
      ((raw i ∆ denseLeafClosingParts G pending parent f i).card : ℝ) ≤ (n : ℝ)^(1-50*b)) :
    ∃ label : V → ZMod n, IsRainbowBijection G label ∧ ∀ v ∉ pending, label v=f v := by
  let S : Finset V := pendingᶜ
  let Used := leafCoreGraph G pending
  let c := reservedColour G S 1 f
  let X := univ.image (fun x : pending => f (parent x))
  let Y := univ \ S.image f
  let Z := univ.erase c \ Used.edgeFinset.image (edgeSum f)
  let A := denseLeafClosingParts G pending parent f
  have hAX : A 0=X := rfl
  have hAY : A 1=Y := rfl
  have hAZ : A 2=Z := rfl
  have hPu (v : pending) : (parent v).val ∉ pending := mem_compl.mp (parent v).property
  have hParLabel : Function.Injective (fun x : pending => f (parent x)) := fun _ _ he =>
    hParent (Subtype.ext (hLabel (parent _).property (parent _).property he))
  have hX : X.card=pending.card := by rw [card_image_of_injective _ hParLabel,card_univ,Fintype.card_coe]
  have hY : Y.card=pending.card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card,card_image_of_injOn hLabel]
    change n-S.card=pending.card
    have hS : S.card+pending.card=Fintype.card V := card_compl_add_card pending
    omega
  let newEdge (v : pending) := s(v.val,(parent v).val)
  have hEdgeInj : Function.Injective newEdge := by
    intro v w he
    rcases (Sym2.mk_eq_mk_iff (p := (v.val,(parent v).val)) (q := (w.val,(parent w).val))).mp he with hp | hp
    · exact Subtype.ext (congrArg Prod.fst hp)
    · have h : v.val=(parent w).val := congrArg Prod.fst hp
      exact (hPu w (h ▸ v.property)).elim
  have hEdges : G.edgeFinset \ Used.edgeFinset = univ.image newEdge := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
      constructor
      · intro he
        obtain ⟨huv,hNo⟩ := mem_sdiff.mp he
        have hAdj : G.Adj u v := G.mem_edgeFinset.mp huv
        by_cases hu : u ∈ pending
        · let x : pending := ⟨u,hu⟩
          have hEq := (hLeaf x).2 v hAdj
          exact mem_image.mpr ⟨x,mem_univ _,congrArg (fun w => s(u,w)) hEq.symm⟩
        by_cases hv : v ∈ pending
        · let x : pending := ⟨v,hv⟩
          have hEq := (hLeaf x).2 u hAdj.symm
          exact mem_image.mpr ⟨x,mem_univ _,(congrArg (fun w => s(v,w)) hEq.symm).trans Sym2.eq_swap⟩
        exact (hNo (Used.mem_edgeFinset.mpr ⟨hAdj,hu,hv⟩)).elim
      · rintro he
        obtain ⟨x,_,he⟩ := mem_image.mp he
        rw [← he]
        exact mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr (hLeaf x).1,
          fun h => (Used.mem_edgeFinset.mp h).2.1 x.property⟩
  have hSub : Used.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v => exact G.mem_edgeFinset.mpr (Used.mem_edgeFinset.mp he).1
  have hUsedColours : Used.edgeFinset.image (edgeSum f) ⊆ (univ : Finset (ZMod n)).erase c := by
    intro x hx
    exact mem_erase.mpr ⟨fun he => (show c ∉ Used.edgeFinset.image (edgeSum f) from hReserve) (he ▸ hx),mem_univ _⟩
  have hColorInj : Set.InjOn (edgeSum f) (Used.edgeFinset : Set (Sym2 V)) :=
    fun _ he _ hf hh => hCore (Used.mem_edgeFinset.mp he) (Used.mem_edgeFinset.mp hf) hh
  have hZ : Z.card=pending.card := by
    rw [card_sdiff_of_subset hUsedColours,card_image_of_injOn hColorInj,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
    have hTreeCard : G.edgeFinset.card+1=n := by
      rw [← Set.ncard_coe_finset,SimpleGraph.coe_edgeFinset]
      simpa only [Nat.card_eq_fintype_card,hN] using hTree.ncard_edgeSet_add_one
    have hCount := congrArg card hEdges
    rw [card_sdiff_of_subset hSub,card_image_of_injective _ hEdgeInj,card_univ,Fintype.card_coe] at hCount
    omega
  let zeroExt (v : V) : ZMod n := if v ∈ pending then 0 else f v
  have hOldSum : (∑ e ∈ Used.edgeFinset,edgeSum zeroExt e) = ∑ e ∈ Used.edgeFinset,edgeSum f e := by
    apply sum_congr rfl
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨_,hu,hv⟩ := Used.mem_edgeFinset.mp he
      simp only [edgeSum_mk,zeroExt,ite_eq_right hu,ite_eq_right hv]
  have hNewSum : (∑ e ∈ G.edgeFinset \ Used.edgeFinset,edgeSum zeroExt e) = ∑ x ∈ X,x := by
    rw [hEdges,sum_image hEdgeInj.injOn,sum_image hParLabel.injOn]
    apply sum_congr rfl
    intro x _
    simp only [newEdge,edgeSum_mk,zeroExt,ite_eq_left x.property,ite_eq_right (hPu x),zero_add]
  have hDegrees : (∑ e ∈ G.edgeFinset,edgeSum zeroExt e) = ∑ v ∈ S, (G.degree v : ZMod n)*f v := by
    rw [sum_edgeSums_eq_sum_degree_mul]
    rw [show S = (univ : Finset V).filter (fun v => v ∉ pending) by ext v; simp [S],sum_filter]
    apply sum_congr rfl
    intro v _
    by_cases hv : v ∈ pending <;> simp [zeroExt,hv]
  have hAll := sum_sdiff (f := edgeSum zeroExt) hSub
  rw [hNewSum,hOldSum,hDegrees] at hAll
  have hFree := sum_sdiff (f := id) (subset_univ (S.image f))
  rw [sum_image hLabel] at hFree
  have hFreeColours := sum_sdiff (f := id) hUsedColours
  rw [sum_image hColorInj] at hFreeColours
  have hErase := sum_erase_add (univ : Finset (ZMod n)) id (mem_univ c)
  have hColour : c = (∑ v ∈ S,f v)-(∑ v ∈ S,(G.degree v : ZMod n)*f v) := by
    simp only [c,reservedColour,Nat.cast_one,sub_self,zero_mul,zero_sub,sub_mul,one_mul,sum_sub_distrib]
    abel
  have hBalance : (∑ x ∈ X,x)+(∑ y ∈ Y,y)=∑ z ∈ Z,z := by
    change (∑ y ∈ Y,y)+(∑ v ∈ S,f v)=∑ x : ZMod n,x at hFree
    change (∑ z ∈ Z,z)+(∑ e ∈ Used.edgeFinset,edgeSum f e)=∑ a ∈ univ.erase c,a at hFreeColours
    change (∑ a ∈ univ.erase c,a)+c=∑ x : ZMod n,x at hErase
    linear_combination hAll+hFree-hFreeColours-hErase+hColour
  have hMatch : PerfectSumMatching A := by
    have hSize (i) : (A i).card = pending.card := by
      fin_cases i
      · exact hX
      · exact hY
      · exact hZ
    apply sum_matching_of_robust_sample hExact _ _ _ _ (fun i => hClose i (hSize i))
    · intro i
      fin_cases i
      · rfl
      · exact hY.trans hX.symm
      · exact hZ.trans hX.symm
    · exact hBalance
    · intro hz
      obtain ⟨x,_,he⟩ := mem_image.mp hz
      exact hMarks x he
    · obtain ⟨r,hr,hf⟩ := hRoots
      exact fun h => (mem_sdiff.mp h).2 (mem_image.mpr ⟨r,hr,hf⟩)
  let P : Set V := pending
  let par (x : P) : (Pᶜ : Set V) := ⟨(parent x).val,hPu x⟩
  let old (v : (Pᶜ : Set V)) := f v
  have hOld : Function.Injective old := fun v w he => Subtype.ext (hLabel (mem_compl.mpr v.property) (mem_compl.mpr w.property) he)
  let mark : P ≃ A 0 := Equiv.ofBijective
    (fun v => ⟨f (parent v),mem_image_of_mem _ (mem_univ _)⟩)
    ⟨fun _ _ he => hParLabel (congrArg Subtype.val he),fun ⟨_,hz⟩ => by
      obtain ⟨v,_,he⟩ := mem_image.mp hz
      exact ⟨v,Subtype.ext he⟩⟩
  have hOldSum' : ∀ e : (G.induce Pᶜ).edgeSet, (e.val.map Subtype.val) ∈ Used.edgeFinset ∧
      edgeSum f (e.val.map Subtype.val)=edgeSum old e.val := by
    rintro ⟨e,he⟩
    revert he
    induction e using Sym2.inductionOn with
    | _ u v => exact fun h => ⟨Used.mem_edgeFinset.mpr ⟨h,u.property,v.property⟩,rfl⟩
  have hUsed : HasDistinctEdgeSums (G.induce Pᶜ) old := by
    intro e he e' he' hh
    have h₁ := hOldSum' ⟨e,he⟩
    have h₂ := hOldSum' ⟨e',he'⟩
    apply Sym2.map.injective Subtype.val_injective
    exact hColorInj h₁.1 h₂.1 (h₁.2.trans (hh.trans h₂.2.symm))
  have hUnused : (A 1 : Set (ZMod n))=(Set.range old)ᶜ := by
    ext x
    simp only [hAY,Y,mem_coe,mem_sdiff,mem_univ,true_and,Set.mem_compl_iff,Set.mem_range,mem_image,old]
    exact not_congr ⟨fun ⟨v,hv,h⟩ => ⟨⟨v,mem_compl.mp hv⟩,h⟩,fun ⟨v,h⟩ => ⟨v,mem_compl.mpr v.property,h⟩⟩
  obtain ⟨label,hLab,hExt⟩ := rainbow_from_dense_leaf_matching P par hLeaf old hOld hUsed A mark
    (fun _ => rfl) hUnused
    (fun k hk e h => (mem_sdiff.mp hk).2 (mem_image.mpr ⟨_,(hOldSum' e).1,(hOldSum' e).2.trans h.symm⟩)) hMatch
  exact ⟨label,hLab,fun v hv => hExt ⟨v,hv⟩⟩

end

end HarmoniousTrees.CompactDense
