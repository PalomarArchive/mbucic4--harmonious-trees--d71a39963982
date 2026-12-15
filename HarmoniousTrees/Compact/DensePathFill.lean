module

public import HarmoniousTrees.Compact.DensePathClose
public import HarmoniousTrees.Compact.DensePathColourPairs

@[expose] public section

/-! Keep the five new labels and six new sums for each path in separate injective arrays. -/

open Finset
open scoped Classical

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {n : ℕ} [NeZero n]

structure PathRows {m : ℕ} (K U : Finset (ZMod n)) (v : ZMod n → Fin m → ZMod n) : Prop where
  mem : ∀ x ∈ K, ∀ j, v x j ∈ U
  inj : ∀ x ∈ K, ∀ y ∈ K, ∀ j k, v x j = v y k → x=y ∧ j=k

def pathInner (f : ZMod n → Fin 7 → ZMod n) (x : ZMod n) (j : Fin 5) : ZMod n :=
  f x j.succ.castSucc

def pathSums (f : ZMod n → Fin 7 → ZMod n) (x : ZMod n) (j : Fin 6) : ZMod n :=
  f x j.castSucc + f x j.succ

structure DensePathFill (K L C : Finset (ZMod n)) where
  value : ZMod n → Fin 7 → ZMod n
  upper : ∀ x ∈ K, value x 0 = x
  lower : ∀ x ∈ K, value x 6 = x+3 • (2 : ZMod n)
  inner : PathRows K L (pathInner value)
  sums : PathRows K C (pathSums value)

def PathPairInj (Z : Finset (ZMod n)) :=
  Set.InjOn (fun x : ZMod n × Bool => x.1+(if x.2 then (2 : ZMod n) else 0))
    (↑(Z ×ˢ (univ : Finset Bool) : Finset (ZMod n × Bool)) : Set (ZMod n × Bool))

theorem PathRows.extend {m : ℕ} {K U V : Finset (ZMod n)} {x : ZMod n}
    {v w : ZMod n → Fin m → ZMod n} (h : PathRows (K.erase x) V v)
    (hSub : V ⊆ U) (hRest : ∀ y, y ≠ x → ∀ j, w y j = v y j)
    (hRow : Function.Injective (w x)) (hMem : ∀ j, w x j ∈ U) (hFresh : ∀ j, w x j ∉ V) :
    PathRows K U w := by
  constructor
  · intro y hy j
    by_cases he : y=x
    · subst y; exact hMem j
    rw [hRest y he]
    exact hSub (h.mem y (mem_erase.mpr ⟨he,hy⟩) j)
  · intro y hy z hz j k he
    by_cases a : y=x
    · subst y
      by_cases b : z=x
      · subst z; exact ⟨rfl,hRow he⟩
      rw [hRest z b] at he
      exact (hFresh j (he.symm ▸ h.mem z (mem_erase.mpr ⟨b,hz⟩) k)).elim
    rw [hRest y a] at he
    by_cases b : z=x
    · subst z
      exact (hFresh k (he ▸ h.mem y (mem_erase.mpr ⟨a,hy⟩) j)).elim
    rw [hRest z b] at he
    exact h.inj y (mem_erase.mpr ⟨a,hy⟩) z (mem_erase.mpr ⟨b,hz⟩) j k he

def innerKey : Fin 5 → Fin 3 ⊕ Fin 2 := ![.inl 0,.inr 0,.inl 1,.inr 1,.inl 2]

def colorKey : Fin 6 → Fin 3 × Bool :=
  ![(0,false),(0,true),(1,false),(1,true),(2,false),(2,true)]

theorem innerKey_injective : Function.Injective innerKey := by decide
theorem colorKey_injective : Function.Injective colorKey := by decide

theorem densePathFill_of_matching (K L Z : Finset (ZMod n))
    (hInside : ∀ x, densePathEven K x ∈ L) (hPair : PathPairInj Z)
    (slots : K × Fin 3 ≃ densePathClosingParts K L Z 0)
    (hSlots : ∀ x, (slots x : ZMod n)=densePathSlot K x)
    (hDisj : Disjoint (densePathClosingParts K L Z 0) (densePathClosingParts K L Z 1))
    (hMatching : PerfectSumMatching (densePathClosingParts K L Z)) :
    Nonempty (DensePathFill K L (pathColourPairSet Z 2)) := by
  let A := densePathClosingParts K L Z
  obtain ⟨free,color,hSums⟩ := ordinary_path_slots_of_matching A (fun x : K => x.val) 2 slots hSlots hMatching
  let f (x : ZMod n) : Fin 7 → ZMod n :=
    if h : x ∈ K then ordinaryPathLabels x 2 (fun j => (free (⟨x,h⟩,j)).val) else 0
  have hf (x : K) : f x.val = ordinaryPathLabels x.val 2 (fun j => (free (x,j)).val) := by
    simp only [f,dite_eq_left x.property]
  let entry (x : K) (p : Fin 3 ⊕ Fin 2) : ZMod n :=
    p.elim (fun j => (free (x,j)).val) (fun j => (slots (x,j.succ)).val)
  have hEntry (x : K) (j : Fin 5) : pathInner f x.val j = entry x (innerKey j) := by
    rw [pathInner,hf]
    fin_cases j
    · rfl
    · simpa [entry,innerKey,ordinaryPathLabels,densePathSlot] using (hSlots (x,1)).symm
    · rfl
    · simpa [entry,innerKey,ordinaryPathLabels,densePathSlot] using (hSlots (x,2)).symm
    · rfl
  have hInj (x y : K) (i j) (h : entry x i = entry y j) : x=y ∧ i=j := by
    rcases i with i | i <;> rcases j with j | j
    · have he : (x,i)=(y,j) := free.injective (Subtype.ext h)
      exact ⟨congrArg Prod.fst he,congrArg Sum.inl (congrArg Prod.snd he)⟩
    · change (free (x,i)).val = (slots (y,j.succ)).val at h
      exact (disjoint_left.mp hDisj (slots (y,j.succ)).property (h ▸ (free (x,i)).property)).elim
    · change (slots (x,i.succ)).val = (free (y,j)).val at h
      exact (disjoint_left.mp hDisj (slots (x,i.succ)).property (h.symm ▸ (free (y,j)).property)).elim
    · have he : (x,i.succ)=(y,j.succ) := slots.injective (Subtype.ext h)
      exact ⟨congrArg Prod.fst he,congrArg Sum.inr (Fin.succ_injective _ (congrArg Prod.snd he))⟩
  let key (x : K) (j : Fin 6) : ZMod n × Bool := ((color (x,(colorKey j).1)).val,(colorKey j).2)
  have hKey (x : K) (j : Fin 6) : key x j ∈ Z ×ˢ (univ : Finset Bool) :=
    mem_product.mpr ⟨(color (x,(colorKey j).1)).property,mem_univ _⟩
  have hCol (x : K) (j : Fin 6) : pathSums f x.val j =
      (key x j).1+(if (key x j).2 then 2 else 0) := by
    rw [pathSums,hf,hSums x j]
    fin_cases j <;> simp [ordinaryPathColors,key,colorKey]
  refine ⟨⟨f,?_,?_,⟨?_,?_⟩,⟨?_,?_⟩⟩⟩
  · intro x hx; rw [hf ⟨x,hx⟩]; rfl
  · intro x hx; rw [hf ⟨x,hx⟩]; rfl
  · intro x hx j
    rw [hEntry ⟨x,hx⟩]
    cases innerKey j with
    | inl i => exact (mem_sdiff.mp (show (free (⟨x,hx⟩,i)).val ∈ L \ univ.image (densePathSlot K)
        from (free (⟨x,hx⟩,i)).property)).1
    | inr i =>
      change (slots (⟨x,hx⟩,i.succ)).val ∈ L
      rw [hSlots]
      exact hInside (⟨x,hx⟩,i)
  · intro x hx y hy j k h
    rw [hEntry ⟨x,hx⟩,hEntry ⟨y,hy⟩] at h
    obtain ⟨a,b⟩ := hInj _ _ _ _ h
    exact ⟨congrArg Subtype.val a,innerKey_injective b⟩
  · intro x hx j
    exact mem_image.mpr ⟨_,hKey ⟨x,hx⟩ j,(hCol ⟨x,hx⟩ j).symm⟩
  · intro x hx y hy j k h
    rw [hCol ⟨x,hx⟩,hCol ⟨y,hy⟩] at h
    have he := hPair (hKey ⟨x,hx⟩ j) (hKey ⟨y,hy⟩ k) h
    have hp : ((⟨x,hx⟩ : K),(colorKey j).1)=(⟨y,hy⟩,(colorKey k).1) :=
      color.injective (Subtype.ext (congrArg Prod.fst he))
    exact ⟨congrArg (fun u : K × Fin 3 => u.1.val) hp,
      colorKey_injective (Prod.ext (congrArg Prod.snd hp) (congrArg (fun p : ZMod n × Bool => p.2) he))⟩

end
end HarmoniousTrees.CompactDense
