module

public import HarmoniousTrees.Compact.ProfileLabels

@[expose] public section

/-! Extend the fixed hub palette to an initial ranked forest table. -/

namespace HarmoniousTrees.Compact

open RankedAffine BoundedSkeletonResidues

variable {I V : Type*} [Fintype I] [DecidableEq V]

noncomputable def embeddedHubLabel (e : I ↪ V) (shift : I → ℤ) (v : V) : ℤ := by
  classical
  exact if h : ∃ i, e i = v then shift h.choose else 0

@[simp] theorem embeddedHubLabel_apply (e : I ↪ V) (shift : I → ℤ) (i : I) :
    embeddedHubLabel e shift (e i) = shift i := by
  unfold embeddedHubLabel
  split
  · rename_i h
    exact congrArg shift (e.injective h.choose_spec)
  · rename_i h
    exact (h ⟨i,rfl⟩).elim

theorem embeddedHubKeyValues_injective {G : SimpleGraph V} [Fintype G.edgeSet]
    (e : I ↪ V) (shift : I → ℤ) (g : I) (hLabel : Function.Injective shift)
    (hAvoid : ∀ {a b}, a ≠ g → b ≠ g → a ≠ b → ∀ c, shift a+shift b ≠ shift c)
    (hPair : ∀ {a b c d}, a ≠ g → b ≠ g → c ≠ g → d ≠ g → a ≠ b → c ≠ d →
      shift a+shift b = shift c+shift d → SameEndpoints (a,b) (c,d)) :
    let hubs := Finset.univ.map e
    Set.InjOn (keyValue (G := G) (embeddedHubLabel e shift))
      (keys hubs (rankedEdges G (e g) hubs) : Set (V ⊕ G.edgeSet)) := by
  classical
  intro hubs x hx y hy h
  have hHub (v : V) (hv : v ∈ hubs) : ∃ i : I, e i = v := by
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hv
    exact ⟨i,hi⟩
  have hRanked (t : G.edgeSet) (ht : t ∈ rankedEdges G (e g) hubs) :
      ∃ a b : I, t.val = s(e a,e b) ∧ a ≠ g ∧ b ≠ g ∧ a ≠ b := by
    obtain ⟨h₁,h₂,ha,hb⟩ := mem_rankedEdges.mp ht
    obtain ⟨a,ea⟩ := hHub _ h₁
    obtain ⟨b,eb⟩ := hHub _ h₂
    have htEq : t.val = s(e a,e b) := by rw [ea,eb,pair_eq_out]
    refine ⟨a,b,htEq,fun h => ha (ea.symm.trans (congrArg e h)),
      fun h => hb (eb.symm.trans (congrArg e h)),?_⟩
    rintro rfl
    have hh : s(e a,e a) ∈ G.edgeSet := htEq ▸ t.property
    change G.Adj (e a) (e a) at hh
    exact hh.ne rfl
  rcases x with x|x <;> rcases y with y|y
  · obtain ⟨a,rfl⟩ := hHub x (mem_key_left.mp hx)
    obtain ⟨b,rfl⟩ := hHub y (mem_key_left.mp hy)
    change embeddedHubLabel e shift (e a) = embeddedHubLabel e shift (e b) at h
    simp only [embeddedHubLabel_apply] at h
    rw [hLabel h]
  · obtain ⟨a,rfl⟩ := hHub x (mem_key_left.mp hx)
    obtain ⟨b,c,he,hb,hc,hbc⟩ := hRanked y (mem_key_right.mp hy)
    change embeddedHubLabel e shift (e a) = edgeSum (embeddedHubLabel e shift) y.val at h
    rw [he,edgeSum_mk,embeddedHubLabel_apply,embeddedHubLabel_apply,embeddedHubLabel_apply] at h
    exact (hAvoid hb hc hbc a h.symm).elim
  · obtain ⟨a,b,he,ha,hb,hab⟩ := hRanked x (mem_key_right.mp hx)
    obtain ⟨c,rfl⟩ := hHub y (mem_key_left.mp hy)
    change edgeSum (embeddedHubLabel e shift) x.val = embeddedHubLabel e shift (e c) at h
    rw [he,edgeSum_mk,embeddedHubLabel_apply,embeddedHubLabel_apply,embeddedHubLabel_apply] at h
    exact (hAvoid ha hb hab c h).elim
  · obtain ⟨a,b,hxEq,ha,hb,hab⟩ := hRanked x (mem_key_right.mp hx)
    obtain ⟨c,d,hyEq,hc,hd,hcd⟩ := hRanked y (mem_key_right.mp hy)
    change edgeSum (embeddedHubLabel e shift) x.val = edgeSum (embeddedHubLabel e shift) y.val at h
    simp only [hxEq,hyEq,edgeSum_mk,embeddedHubLabel_apply] at h
    apply congrArg Sum.inr
    apply Subtype.ext
    rw [hxEq,hyEq]
    rcases hPair ha hb hc hd hab hcd h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact Sym2.eq_swap

noncomputable def MultiHubLabels.rankedSeed {k : ℕ} {lim : Fin k → ℝ}
    (L : MultiHubLabels lim) {G : SimpleGraph V} [Fintype G.edgeSet]
    (e : Fin k ↪ V) (child : G.edgeSet → V) :
    RankedPartial (e L.root) child (Finset.univ.map e) (Finset.univ.map e) ∅ :=
  RankedPartial.prescribe _ _ _ _ (embeddedHubLabel e L.label)
    ((embeddedHubLabel_apply e L.label L.root).trans L.zero)
    (embeddedHubKeyValues_injective e L.label L.root L.injective L.sumAvoids L.sumDistinct)

noncomputable def oneHubRankedSeed {G : SimpleGraph V} [Fintype G.edgeSet]
    (e : Fin 1 ↪ V) (child : G.edgeSet → V) :
    RankedPartial (e 0) child (Finset.univ.map e) (Finset.univ.map e) ∅ :=
  RankedPartial.prescribe _ _ _ _ (embeddedHubLabel e (fun _ => 0))
    (embeddedHubLabel_apply e _ 0)
    (embeddedHubKeyValues_injective e (fun _ => 0) 0 (fun _ _ _ => Subsingleton.elim _ _)
      (fun {a _b} ha _ _ _ => (ha (Subsingleton.elim a 0)).elim)
      (fun {a _b _c _d} ha _ _ _ _ _ _ => (ha (Subsingleton.elim a 0)).elim))

end HarmoniousTrees.Compact
