module

public import HarmoniousTrees.Compact.HubLabels

@[expose] public section

/-! Distinguish the actual unordered pairs of vertices in the compact palette. -/

namespace HarmoniousTrees.Compact

open BoundedSkeletonResidues

namespace HubExpression

def ordinarySupport {s : ℕ} : Option (BinaryCode s) → Finset (Vertex s)
  | none => ∅
  | some (.single i) => {.ordinary i}
  | some (.pair i) => {.ordinary i.lower, .ordinary i.upper}

def support {s : ℕ} (x : HubExpression s) : Finset (Vertex s) :=
  (if x.negativeHub then {Vertex.u} else ∅) ∪
    ((if x.positiveHub then {Vertex.v} else ∅) ∪ ordinarySupport x.ordinary)

def ofVertex {s : ℕ} : Vertex s → HubExpression s
  | .hub => ⟨false,false,none⟩
  | .u => ⟨true,false,none⟩
  | .v => ⟨false,true,none⟩
  | .ordinary i => ⟨false,false,some (.single i)⟩

theorem support_ofVertex {s : ℕ} (w : Vertex s) :
    (ofVertex w).support = ({w} : Finset (Vertex s)).erase .hub := by
  cases w <;> simp [ofVertex,support,ordinarySupport,Finset.erase_eq_of_notMem]

theorem support_ofVertex_card {s : ℕ} (w : Vertex s) :
    (ofVertex w).support.card ≤ 1 := by
  rw [support_ofVertex]
  exact (Finset.card_erase_le).trans (by simp)

end HubExpression

namespace HubPalette

variable {s : ℕ} {g u v : ℝ} {weights : Fin s → ℝ}
variable (P : HubPalette s g u v weights)

def label (x : Vertex s) : ℤ :=
  (HubExpression.ofVertex x).eval P.parameters.A P.parameters.B P.parameters.t

@[simp] theorem label_zero : P.label .hub = 0 := by
  simp [label,HubExpression.ofVertex,HubExpression.eval,HubExpression.flag,HubExpression.dyadic]

@[simp] theorem label_u : P.label .u = -P.parameters.A := by
  simp [label,HubExpression.ofVertex,HubExpression.eval,HubExpression.flag,HubExpression.dyadic]

@[simp] theorem label_v : P.label .v = P.parameters.B := by
  simp [label,HubExpression.ofVertex,HubExpression.eval,HubExpression.flag,HubExpression.dyadic]

@[simp] theorem label_ordinary (i : Fin s) : P.label (.ordinary i) = P.ordinaryLabel i := by
  simp [label,HubExpression.ofVertex,HubExpression.eval,HubExpression.flag,HubExpression.dyadic,
    BinaryCode.value,ordinaryLabel]

theorem label_injective : Function.Injective P.label := by
  intro a b hab
  have h := congrArg HubExpression.support (HubExpression.eval_injective P.parameters hab)
  rw [HubExpression.support_ofVertex,HubExpression.support_ofVertex] at h
  by_cases ha : a = .hub
  · subst a
    by_contra hb
    have hb' : b ∈ (({b} : Finset (Vertex s)).erase .hub) :=
      Finset.mem_erase.mpr ⟨Ne.symm hb,Finset.mem_singleton_self _⟩
    simp [← h] at hb'
  · have ha' : a ∈ (({a} : Finset (Vertex s)).erase .hub) := Finset.mem_erase.mpr ⟨ha,Finset.mem_singleton_self _⟩
    rw [h] at ha'
    exact Finset.mem_singleton.mp (Finset.mem_of_mem_erase ha')

theorem pair_expression {a b : Vertex s} (hne : a ≠ b) :
    ∃ e : HubExpression s, e.support = ({a,b} : Finset (Vertex s)).erase .hub ∧
      e.eval P.parameters.A P.parameters.B P.parameters.t = P.label a + P.label b := by
  have hSwap (x y : Vertex s) (e : HubExpression s)
      (he₁ : e.support = ({x,y} : Finset (Vertex s)).erase .hub)
      (he₂ : e.eval P.parameters.A P.parameters.B P.parameters.t = P.label x + P.label y) :
      e.support = ({y,x} : Finset (Vertex s)).erase .hub ∧
        e.eval P.parameters.A P.parameters.B P.parameters.t = P.label y + P.label x := by
    rw [Finset.pair_comm,add_comm (P.label y) (P.label x)]
    exact ⟨he₁,he₂⟩
  have hHub (x : Vertex s) (hx : x ≠ .hub) :
      (HubExpression.ofVertex x).support = ({.hub,x} : Finset (Vertex s)).erase .hub ∧
        (HubExpression.ofVertex x).eval P.parameters.A P.parameters.B P.parameters.t =
          P.label .hub + P.label x := by
    constructor
    · rw [HubExpression.support_ofVertex,Finset.erase_insert (by simp [Ne.symm hx]),
        Finset.erase_eq_of_notMem (by simp [Ne.symm hx])]
    · change P.label x = P.label .hub + P.label x
      simp
  cases a <;> cases b
  · exact (hne rfl).elim
  · exact ⟨.ofVertex .u, hHub .u (Ne.symm hne)⟩
  · exact ⟨.ofVertex .v, hHub .v (Ne.symm hne)⟩
  · rename_i i
    exact ⟨.ofVertex (.ordinary i), hHub (.ordinary i) (Ne.symm hne)⟩
  · exact ⟨.ofVertex .u, hSwap .hub .u _ (hHub .u hne).1 (hHub .u hne).2⟩
  · exact (hne rfl).elim
  · refine ⟨⟨true,true,none⟩,?_,?_⟩
    · simp [HubExpression.support,HubExpression.ordinarySupport,Finset.erase_eq_of_notMem]
    · simp [HubExpression.eval,HubExpression.flag,HubExpression.dyadic]; ring
  · rename_i i
    refine ⟨⟨true,false,some (.single i)⟩,?_,?_⟩
    · simp [HubExpression.support,HubExpression.ordinarySupport,Finset.erase_eq_of_notMem]
    · simp [HubExpression.eval,HubExpression.flag,HubExpression.dyadic,BinaryCode.value,ordinaryLabel]; ring
  · exact ⟨.ofVertex .v, hSwap .hub .v _ (hHub .v hne).1 (hHub .v hne).2⟩
  · refine ⟨⟨true,true,none⟩,hSwap .u .v _ ?_ ?_⟩
    · simp [HubExpression.support,HubExpression.ordinarySupport,Finset.erase_eq_of_notMem]
    · simp [HubExpression.eval,HubExpression.flag,HubExpression.dyadic]; ring
  · exact (hne rfl).elim
  · rename_i i
    refine ⟨⟨false,true,some (.single i)⟩,?_,?_⟩
    · simp [HubExpression.support,HubExpression.ordinarySupport,Finset.erase_eq_of_notMem]
    · simp [HubExpression.eval,HubExpression.flag,HubExpression.dyadic,BinaryCode.value,ordinaryLabel]; ring
  · rename_i i
    exact ⟨.ofVertex (.ordinary i),
      hSwap .hub (.ordinary i) _ (hHub (.ordinary i) hne).1 (hHub (.ordinary i) hne).2⟩
  · rename_i i
    refine ⟨⟨true,false,some (.single i)⟩,hSwap .u (.ordinary i) _ ?_ ?_⟩
    · simp [HubExpression.support,HubExpression.ordinarySupport,Finset.erase_eq_of_notMem]
    · simp [HubExpression.eval,HubExpression.flag,HubExpression.dyadic,BinaryCode.value,ordinaryLabel]; ring
  · rename_i i
    refine ⟨⟨false,true,some (.single i)⟩,hSwap .v (.ordinary i) _ ?_ ?_⟩
    · simp [HubExpression.support,HubExpression.ordinarySupport,Finset.erase_eq_of_notMem]
    · simp [HubExpression.eval,HubExpression.flag,HubExpression.dyadic,BinaryCode.value,ordinaryLabel]; ring
  · rename_i i j
    have hij : i ≠ j := fun h => hne (congrArg Vertex.ordinary h)
    have hPair (x y : Fin s) (hxy : x < y) :
        let e : HubExpression s := ⟨false,false,some (.pair ⟨x,y,hxy⟩)⟩
        e.support = ({.ordinary x,.ordinary y} : Finset (Vertex s)).erase .hub ∧
          e.eval P.parameters.A P.parameters.B P.parameters.t =
            P.label (.ordinary x) + P.label (.ordinary y) := by
      dsimp only
      constructor
      · simp [HubExpression.support,HubExpression.ordinarySupport,Finset.erase_eq_of_notMem]
      · simp [HubExpression.eval,HubExpression.flag,HubExpression.dyadic,BinaryCode.value,PairIndex.value,ordinaryLabel]
        push_cast
        ring
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨_,hPair i j h⟩
    · exact ⟨_, hSwap (.ordinary j) (.ordinary i) _ (hPair j i h).1 (hPair j i h).2⟩

theorem off_hub_sum_avoids_labels {a b : Vertex s} (ha : a ≠ .hub) (hb : b ≠ .hub)
    (hne : a ≠ b) (c : Vertex s) : P.label a + P.label b ≠ P.label c := by
  intro h
  obtain ⟨e,he₁,he₂⟩ := P.pair_expression hne
  have he : e = .ofVertex c := HubExpression.eval_injective P.parameters (he₂.trans h)
  have hCard := HubExpression.support_ofVertex_card c
  rw [← he,he₁,Finset.erase_eq_of_notMem (by simp [Ne.symm ha,Ne.symm hb]),Finset.card_pair hne] at hCard
  omega

private theorem erase_hub_preserves_pair_equality {x y a b : Vertex s}
    (hxy : x ≠ y) (hab : a ≠ b)
    (h : ({x,y} : Finset (Vertex s)).erase .hub = ({a,b} : Finset (Vertex s)).erase .hub) :
    ({x,y} : Finset (Vertex s)) = {a,b} := by
  have hm : Vertex.hub ∈ ({x,y} : Finset (Vertex s)) ↔ Vertex.hub ∈ ({a,b} : Finset (Vertex s)) := by
    have hc := congrArg Finset.card h
    constructor <;> intro hin
    · by_contra hn
      rw [Finset.card_erase_of_mem hin,Finset.erase_eq_of_notMem hn,Finset.card_pair hxy,Finset.card_pair hab] at hc
      omega
    · by_contra hn
      rw [Finset.card_erase_of_mem hin,Finset.erase_eq_of_notMem hn,Finset.card_pair hxy,Finset.card_pair hab] at hc
      omega
  ext w
  by_cases hw : w = .hub
  · subst w
    exact hm
  · have he := Finset.ext_iff.mp h w
    exact ⟨fun h => (Finset.mem_erase.mp (he.mp (Finset.mem_erase.mpr ⟨hw,h⟩))).2,
      fun h => (Finset.mem_erase.mp (he.mpr (Finset.mem_erase.mpr ⟨hw,h⟩))).2⟩

theorem pair_sums_distinct {x y a b : Vertex s} (hxy : x ≠ y) (hab : a ≠ b)
    (h : P.label x + P.label y = P.label a + P.label b) : SameEndpoints (x,y) (a,b) := by
  obtain ⟨e,he₁,he₂⟩ := P.pair_expression hxy
  obtain ⟨f,hf₁,hf₂⟩ := P.pair_expression hab
  have hf : e = f := HubExpression.eval_injective P.parameters (he₂.trans (h.trans hf₂.symm))
  have hSupport : ({x,y} : Finset (Vertex s)).erase .hub = ({a,b} : Finset (Vertex s)).erase .hub :=
    he₁.symm.trans (hf ▸ hf₁)
  have hPairs := erase_hub_preserves_pair_equality hxy hab hSupport
  have hx : x ∈ ({a,b} : Finset (Vertex s)) := hPairs ▸ Finset.mem_insert_self x {y}
  have hy : y ∈ ({a,b} : Finset (Vertex s)) := hPairs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact (hxy (hx.trans hy.symm)).elim
  · exact Or.inl ⟨hx,hy⟩
  · exact Or.inr ⟨hx,hy⟩
  · exact (hxy (hx.trans hy.symm)).elim

end HubPalette

end HarmoniousTrees.Compact
