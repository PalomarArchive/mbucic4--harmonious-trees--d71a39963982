module

public import HarmoniousTrees.Compact.DenseStarField
public import HarmoniousTrees.Compact.DenseStarRetention

@[expose] public section

/-! Discard the sites conflicting with the core only once, then realise the retained stars on the actual graph. -/

open Finset Filter
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {S stars H : Finset V} {n : ℕ} [NeZero n] {b : ℝ}

def blocked (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset V)
    (f : V → ZMod n) (π : ZMod n ≃ ZMod n) :=
  S.image f ∪ (denseUsedColours T S f).map π.symm.toEmbedding

theorem blocked_card (hT : T.IsAcyclic) (S : Finset V) (f : V → ZMod n) (π : ZMod n ≃ ZMod n) :
    (blocked T S f π).card ≤ 2*S.card := by
  unfold blocked
  apply (card_union_le _ _).trans
  rw [card_map,two_mul]
  exact Nat.add_le_add card_image_le (denseUsedColours_card T hT _ _)

theorem not_blocked {f : V → ZMod n} {π : ZMod n ≃ ZMod n} {x}
    (h : x ∉ blocked T S f π) : x ∉ S.image f ∧ π x ∉ denseUsedColours T S f :=
  ⟨fun hx => h (mem_union_left _ hx),fun hx => h (mem_union_right _
    (Finset.mem_map.mpr ⟨_,hx,π.symm_apply_apply x⟩))⟩

namespace StarField

variable (F : StarField T S stars H)

abbrev schedule (F : StarField T S stars H) (f : V → ZMod n) :=
  StarLayout F.quota (fun i => f (F.centre i)) (2*S.card)

theorem exists_schedule (i₀ : H) (hn : Fintype.card V = n) (f : V → ZMod n)
    (hf : ∀ v ∈ S, (f v).val < 2*S.card) : Nonempty (F.schedule f) :=
  exists_star_layout i₀ _ _ _ (by rw [F.total]; exact (card_le_univ _).trans_eq hn)
    (fun i => (hf _ (F.centre i).property).le)

theorem realise (hT : T.IsAcyclic) (f : V → ZMod n) (hPart : DensePartial T S f)
    (P : StarLayout F.quota (fun i => f (F.centre i)) (2*S.card))
    (R : Finset (ZMod n))
    (h : starQuotaError univ P.blocks F.quota R < (n:ℝ)^(1-100*b)) :
    ∃ (filled : Finset V) (g : V → ZMod n), filled ⊆ stars ∧
      stars.card ≤ filled.card + denseSlack n b + 4*S.card ∧ R.card ≤ stars.card + denseSlack n b ∧
      DensePartial T (S ∪ filled) g ∧ (∀ v ∈ S, g v = f v) ∧
      DenseStarFootprint T S (S ∪ filled) f g R (R.map P.π.toEmbedding) ∧
      ∀ v ∈ filled, g v ∈ R := by
  obtain ⟨pos,hPlan,hSites,hDis,hLoss⟩ := P.trim R (blocked T S f P.π) h
  obtain ⟨U,g,hU,hCard,hG,hOld,hFoot,hLabels⟩ :=
    F.assign f hPart pos P.π hDis hPlan R
      (fun i x hx => ⟨(hSites i x hx).1,(hSites i x hx).2.2⟩)
      (fun i x hx => (not_blocked (hSites i x hx).2.1).1)
      (fun i x hx => (not_blocked (hSites i x hx).2.1).2)
  have hc := (P.count R h).1
  rw [F.total] at hLoss hc
  have hB := blocked_card hT S f P.π
  exact ⟨U,g,hU,by omega,hc,hG,hOld,hFoot,hLabels⟩

end StarField

end

end HarmoniousTrees.CompactDense
