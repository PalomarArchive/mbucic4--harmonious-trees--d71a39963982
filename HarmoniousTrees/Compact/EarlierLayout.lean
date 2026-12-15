module

public import HarmoniousTrees.Compact.CoreForms

@[expose] public section

/-! The extra endpoints are distinct from the actual core's labels and colours,
and the physical walk sites occupy a separate numerical range. -/

namespace HarmoniousTrees.Compact

open RankedAffine

theorem AffineForm.eq_of_eval_eq {Batch : Type*} [DecidableEq Batch] [Fintype Batch]
    {a b : AffineForm Batch ℤ} (h : ∀ values : Batch → ℤ, a.eval values = b.eval values) : a = b := by
  have hConstant : a.constant = b.constant := by simpa [AffineForm.eval] using h (fun _ => 0)
  refine AffineForm.ext (funext fun x => ?_) hConstant
  have hx := h (fun y => if y = x then 1 else 0)
  simp [AffineForm.eval, mul_ite, hConstant] at hx
  exact hx

theorem keyed_layout_forms_injective {Batch Req Old : Type*} [DecidableEq Batch]
    {digit : Batch → ℤ} {Q : ℤ} (hQ : 0 < Q) (hDigits : ∀ b, 3 * Q ≤ |digit b|)
    (old : Old → EarlierSite Batch) (hOld : Function.Injective old) (hValid : ∀ i, (old i).valid Q)
    (site : Req → AffineForm Batch ℤ) (index : Req ↪ Old)
    (hKey : ∀ r, site r = (old (index r)).form digit) : Function.Injective site := by
  intro a b h
  rw [hKey, hKey] at h
  exact index.injective (hOld (EarlierSite.form_injective_on hQ hDigits (hValid _) (hValid _) h))

inductive ExtraSite (Exception Provider Walk : Type*) where
  | exception (x : Exception)
  | provider (x : Provider) (finish : Bool)
  | walk (x : Walk)

def ExtraSite.equiv (Exception Provider Walk : Type*) :
    ExtraSite Exception Provider Walk ≃ Exception ⊕ ((Provider × Bool) ⊕ Walk) where
  toFun
    | .exception x => .inl x
    | .provider x side => .inr (.inl (x, side))
    | .walk x => .inr (.inr x)
  invFun
    | .inl x => .exception x
    | .inr (.inl (x, side)) => .provider x side
    | .inr (.inr x) => .walk x
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with x | (⟨x, side⟩ | x) <;> rfl

instance {Exception Provider Walk : Type*} [Fintype Exception] [Fintype Provider] [Fintype Walk] :
    Fintype (ExtraSite Exception Provider Walk) := Fintype.ofEquiv _ (ExtraSite.equiv _ _ _).symm

def extraEarlierForm {Batch Exception Provider Walk : Type*} (Q : ℤ) (exceptionLabel : Exception → ℤ)
    (tag : ProviderTags Provider Batch) (parentLabel : Provider → ℤ) (walkSite : Walk → ℤ) :
    ExtraSite Exception Provider Walk → EarlierSite Batch
  | .exception x => .constant (exceptionLabel x - Q)
  | .provider x finish => .provider (tag.batch x) (2 * tag.sign x) (tag.shifted x) (if finish then parentLabel x else 0)
  | .walk x => .constant (walkSite x)

theorem extraEarlier_support {Batch Exception Provider Walk : Type*}
    [DecidableEq Batch] [Fintype Batch] [Fintype Exception] [Fintype Provider] [Fintype Walk]
    (Q : ℤ) (exceptionLabel : Exception → ℤ) (tag : ProviderTags Provider Batch)
    (parentLabel : Provider → ℤ) (walkSite : Walk → ℤ) (digit : Batch → ℤ) (b : Batch) :
    ((Finset.univ : Finset (ExtraSite Exception Provider Walk)).filter
        (fun k => b ∈ ((extraEarlierForm Q exceptionLabel tag parentLabel walkSite k).form digit).support)).card ≤
      2 * (Finset.univ.filter (fun x => tag.batch x = b)).card := by
  classical
  let holders := Finset.univ.filter (fun x => tag.batch x = b)
  let embed : Provider × Bool ↪ ExtraSite Exception Provider Walk :=
    ⟨fun z => .provider z.1 z.2, fun _ _ h => Prod.ext (ExtraSite.provider.inj h).1 (ExtraSite.provider.inj h).2⟩
  let all := (holders ×ˢ (Finset.univ : Finset Bool)).map embed
  have hSub : ((Finset.univ : Finset (ExtraSite Exception Provider Walk)).filter
      (fun k => b ∈ ((extraEarlierForm Q exceptionLabel tag parentLabel walkSite k).form digit).support)) ⊆ all := by
    intro k hk
    have h := (Finset.mem_filter.mp hk).2
    cases k with
    | exception x => simp [extraEarlierForm, EarlierSite.form, AffineForm.mem_support] at h
    | walk x => simp [extraEarlierForm, EarlierSite.form, AffineForm.mem_support] at h
    | provider x s =>
      have hb : b = tag.batch x := by
        by_contra hn
        simp [extraEarlierForm, EarlierSite.form, AffineForm.mem_support, providerForm, singleAxis, hn] at h
      exact Finset.mem_map.mpr ⟨(x, s), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.symm⟩,
        Finset.mem_univ _⟩, rfl⟩
  have hCard := Finset.card_le_card hSub
  simpa [all, holders, Finset.card_product, Nat.mul_comm] using hCard

theorem old_and_extra_forms {Batch Old Exception Provider Walk : Type*} {Q : ℤ} (hQ : 0 < Q)
    (old : Old → EarlierSite Batch) (hOldInj : Function.Injective old) (hOldValid : ∀ x, (old x).valid Q)
    (hOldConstant : ∀ x z, old x = .constant z → -2 * Q ≤ 10 * z)
    (hOldProvider : ∀ x b s t n, old x = .provider b s t n → s = 1 ∨ s = -1)
    (exceptionLabel : Exception → ℤ) (hExcInj : Function.Injective exceptionLabel)
    (hExc : ∀ x, |10 * exceptionLabel x| ≤ Q ∧ exceptionLabel x ≠ 0)
    (tag : ProviderTags Provider Batch) (hTag : Function.Injective tag.signature)
    (hSign : ∀ x, tag.sign x = 1 ∨ tag.sign x = -1)
    (parentLabel : Provider → ℤ) (hParent : ∀ x, |10 * parentLabel x| ≤ Q ∧ parentLabel x ≠ 0)
    (walkSite : Walk → ℤ) (hWalkInj : Function.Injective walkSite)
    (hWalk : ∀ x, walkSite x ≤ -2 * Q ∨ walkSite x = -Q) :
    let all := Sum.elim old (extraEarlierForm Q exceptionLabel tag parentLabel walkSite)
    Function.Injective all ∧ ∀ x, (all x).valid Q := by
  let extra := extraEarlierForm Q exceptionLabel tag parentLabel walkSite
  have hExtraWalk (x : Exception) (y : Walk) : exceptionLabel x - Q ≠ walkSite y := by
    have h := abs_le.mp (hExc x).1
    have hn := (hExc x).2
    rcases hWalk y with hw | hw <;> omega
  have hExtraInj : Function.Injective extra := by
    intro a b he
    cases a with
    | exception x =>
      cases b with
      | exception y =>
        have h : exceptionLabel x - Q = exceptionLabel y - Q := EarlierSite.constant.inj he
        exact congrArg ExtraSite.exception (hExcInj (by omega))
      | provider y finish => cases he
      | walk y => exact (hExtraWalk x y (EarlierSite.constant.inj he)).elim
    | provider x d =>
      cases b with
      | exception y => cases he
      | provider y e =>
        obtain ⟨hb, hs, ht, hn⟩ := EarlierSite.provider.inj he
        have hSignEq : tag.sign x = tag.sign y := by omega
        have h := hTag (Prod.ext hb (Prod.ext hSignEq ht))
        subst y
        apply congrArg (ExtraSite.provider x)
        have hNZ := (hParent x).2
        cases d <;> cases e
        · rfl
        · exact (hNZ (by simpa using hn.symm)).elim
        · exact (hNZ (by simpa using hn)).elim
        · rfl
      | walk y => cases he
    | walk x =>
      cases b with
      | exception y => exact (hExtraWalk y x (EarlierSite.constant.inj he.symm)).elim
      | provider y finish => cases he
      | walk y => exact congrArg ExtraSite.walk (hWalkInj (EarlierSite.constant.inj he))
  have hCross (x : Old) (y : ExtraSite Exception Provider Walk) : old x ≠ extra y := by
    intro he
    cases y with
    | exception w =>
      have h := hOldConstant x _ he
      change -2 * Q ≤ 10 * (exceptionLabel w - Q) at h
      have hs := (abs_le.mp (hExc w).1).2
      omega
    | provider w finish =>
      have h := hOldProvider x _ _ _ _ he
      change 2 * tag.sign w = 1 ∨ 2 * tag.sign w = -1 at h
      have hs := hSign w
      omega
    | walk w =>
      have h := hOldConstant x _ he
      change -2 * Q ≤ 10 * walkSite w at h
      rcases hWalk w with hs | hs <;> omega
  constructor
  · rintro (x | x) (y | y) he
    · exact congrArg Sum.inl (hOldInj he)
    · exact (hCross x y he).elim
    · exact (hCross y x he.symm).elim
    · exact congrArg Sum.inr (hExtraInj he)
  · rintro (x | x)
    · exact hOldValid x
    · cases x with
      | exception x => trivial
      | provider x finish =>
        change (2 * tag.sign x = 1 ∨ 2 * tag.sign x = -1 ∨ 2 * tag.sign x = 2 ∨ 2 * tag.sign x = -2) ∧
          |10 * (if finish then parentLabel x else 0)| ≤ Q
        have hs := hSign x
        refine ⟨by omega, ?_⟩
        cases finish
        · simpa only [Bool.false_eq_true, ite_false, mul_zero, abs_zero] using hQ.le
        · exact (hParent x).1
      | walk x => trivial

variable {V Batch : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]

theorem coreEarlierSite_constant_lower {g q : V} {child : G.edgeSet → V} {used providers prescribed : Finset V}
    {forbidden : Finset ℤ} (old : RankedPartial g child prescribed used forbidden)
    (hg : g ∈ used) (hDisj : Disjoint used providers)
    (hIndependent : ∀ u ∈ providers, ∀ v ∈ providers, ¬G.Adj u v)
    (tag : ProviderTags V Batch) {Q : ℤ} (hQ : 0 < Q) (hHigh : old.label q = Q)
    (hSmall : ∀ v ∈ used, v ≠ q → |10 * old.label v| ≤ Q)
    (k : V ⊕ G.edgeSet) (hk : k ∈ keys (used ∪ providers) (rankedEdges G g (used ∪ providers)))
    (z : ℤ) (hz : coreEarlierSite providers tag old.label k = .constant z) : -2 * Q ≤ 10 * z := by
  have hLower (v : V) (hv : v ∈ used) : -Q ≤ 10 * old.label v := by
    by_cases h : v = q
    · rw [h, hHigh]; omega
    · exact (abs_le.mp (hSmall v hv h)).1
  rcases core_site_cases old hg hDisj hIndependent tag k hk with ⟨hKey, he⟩ | ⟨u, hu, v, hv, he, hRole⟩
  · have hval : z = keyValue old.label k := EarlierSite.constant.inj (hz.symm.trans he)
    rw [hval]
    rcases k with v | e
    · have hh := hLower v (mem_key_left.mp hKey)
      change -2 * Q ≤ 10 * old.label v
      omega
    · obtain ⟨hFirst, hSecond, _, _⟩ := mem_rankedEdges.mp (mem_key_right.mp hKey)
      have h₁ := hLower _ hFirst
      have h₂ := hLower _ hSecond
      change -2 * Q ≤ 10 * edgeSum old.label e.val
      rw [← pair_eq_out e, edgeSum_mk]
      omega
  · simp [hz, ProviderTags.site] at he

theorem coreEarlierSite_constant_bound {g q : V} {child : G.edgeSet → V} {used providers prescribed : Finset V}
    {forbidden : Finset ℤ} (old : RankedPartial g child prescribed used forbidden)
    (hg : g ∈ used) (hDisj : Disjoint used providers)
    (hIndependent : ∀ u ∈ providers, ∀ v ∈ providers, ¬G.Adj u v)
    (tag : ProviderTags V Batch) {Q : ℤ} (hQ : 0 < Q) (hHigh : old.label q = Q)
    (hSmall : ∀ v ∈ used, v ≠ q → |10 * old.label v| ≤ Q)
    (k : V ⊕ G.edgeSet) (hk : k ∈ keys (used ∪ providers) (rankedEdges G g (used ∪ providers)))
    (z : ℤ) (hz : coreEarlierSite providers tag old.label k = .constant z) : |z| ≤ 2 * Q := by
  have hBound (v : V) (hv : v ∈ used) : |old.label v| ≤ Q := by
    by_cases h : v = q
    · rw [h, hHigh, abs_of_pos hQ]
    · have hV := abs_le.mp (hSmall v hv h)
      exact abs_le.mpr ⟨by omega, by omega⟩
  rcases core_site_cases old hg hDisj hIndependent tag k hk with ⟨hKey, he⟩ | ⟨u, hu, v, hv, he, hRole⟩
  · have hval : z = keyValue old.label k := EarlierSite.constant.inj (hz.symm.trans he)
    rw [hval]
    rcases k with v | e
    · exact (hBound v (mem_key_left.mp hKey)).trans (by omega)
    · obtain ⟨hFirst, hSecond, _, _⟩ := mem_rankedEdges.mp (mem_key_right.mp hKey)
      change |edgeSum old.label e.val| ≤ 2 * Q
      rw [← pair_eq_out e, edgeSum_mk]
      exact (abs_add_le ..).trans (by have := hBound _ hFirst; have := hBound _ hSecond; omega)
  · simp [hz, ProviderTags.site] at he

theorem coreEarlierSite_provider_unit {g : V} {child : G.edgeSet → V} {used providers prescribed : Finset V}
    {forbidden : Finset ℤ} (old : RankedPartial g child prescribed used forbidden)
    (hg : g ∈ used) (hDisj : Disjoint used providers)
    (hIndependent : ∀ u ∈ providers, ∀ v ∈ providers, ¬G.Adj u v)
    (tag : ProviderTags V Batch) (hSign : ∀ v ∈ providers, tag.sign v = 1 ∨ tag.sign v = -1)
    (k : V ⊕ G.edgeSet) (hk : k ∈ keys (used ∪ providers) (rankedEdges G g (used ∪ providers)))
    (b : Batch) (s : ℤ) (t : Bool) (n : ℤ) (he : coreEarlierSite providers tag old.label k = .provider b s t n) :
    s = 1 ∨ s = -1 := by
  rcases core_site_cases old hg hDisj hIndependent tag k hk with ⟨_, h⟩ | ⟨u, hu, v, hv, h, hRole⟩
  · simp [he] at h
  · have hEq : s = tag.sign u := (EarlierSite.provider.inj (he.symm.trans h)).2.1
    rw [hEq]
    exact hSign u hu

theorem coreEarlierSite_provider_neighbour {g : V} {child : G.edgeSet → V} {used providers prescribed : Finset V}
    {forbidden : Finset ℤ} (old : RankedPartial g child prescribed used forbidden)
    (hg : g ∈ used) (hDisj : Disjoint used providers)
    (hIndependent : ∀ u ∈ providers, ∀ v ∈ providers, ¬G.Adj u v)
    (tag : ProviderTags V Batch)
    (k : V ⊕ G.edgeSet) (hk : k ∈ keys (used ∪ providers) (rankedEdges G g (used ∪ providers)))
    {b : Batch} {s : ℤ} {t : Bool} {n : ℤ} (he : coreEarlierSite providers tag old.label k = .provider b s t n) :
    ∃ v ∈ providers, ∃ w ∈ used, tag.batch v = b ∧ old.label w = n ∧ (w = g ∨ G.Adj v w) := by
  rcases core_site_cases old hg hDisj hIndependent tag k hk with ⟨_, h⟩ | ⟨v, hv, w, hw, h, hRole⟩
  · simp [he] at h
  · obtain ⟨hB, _, _, hN⟩ := EarlierSite.provider.inj (h.symm.trans he)
    refine ⟨v, hv, w, hw, hB, hN, ?_⟩
    rcases hRole with ⟨hRoot, _⟩ | ⟨_, e, _, hEdge⟩
    · exact Or.inl hRoot
    · exact Or.inr (show s(v, w) ∈ G.edgeSet from hEdge ▸ e.property)

theorem constant_child_avoids_provider_form {g : V} {child : G.edgeSet → V}
    {used providers prescribed : Finset V} {forbidden : Finset ℤ}
    (old : RankedPartial g child prescribed used forbidden) (hg : g ∈ used) (hDisj : Disjoint used providers)
    (hIndependent : ∀ u ∈ providers, ∀ v ∈ providers, ¬G.Adj u v) (tag : ProviderTags V Batch)
    {x : V} (hx : x ∈ used) (hxg : x ≠ g) {b : Batch}
    (hAvoid : ∀ v ∈ providers, G.Adj v x → tag.batch v ≠ b)
    (k : V ⊕ G.edgeSet) (hk : k ∈ keys (used ∪ providers) (rankedEdges G g (used ∪ providers)))
    {s : ℤ} {t : Bool} {n : ℤ} (he : coreEarlierSite providers tag old.label k = .provider b s t n) :
    old.label x ≠ n := by
  intro h
  obtain ⟨v, hv, w, hw, hvb, hwn, hOwner⟩ := coreEarlierSite_provider_neighbour old hg hDisj hIndependent tag k hk he
  have hEq : x = w := Sum.inl.inj (old.distinct (mem_key_left.mpr hx) (mem_key_left.mpr hw) (h.trans hwn.symm))
  rcases hOwner with hZero | hAdj
  · exact hxg (hEq.trans hZero)
  · exact hAvoid v hv (hEq.symm ▸ hAdj) hvb

theorem constant_colour_avoids_provider_form {g : V} {child : G.edgeSet → V}
    {used providers prescribed : Finset V} {forbidden : Finset ℤ}
    (old : RankedPartial g child prescribed used forbidden) (hg : g ∈ used) (hDisj : Disjoint used providers)
    (hIndependent : ∀ u ∈ providers, ∀ v ∈ providers, ¬G.Adj u v) (tag : ProviderTags V Batch)
    (e : G.edgeSet) (he : e ∈ rankedEdges G g used)
    (k : V ⊕ G.edgeSet) (hk : k ∈ keys (used ∪ providers) (rankedEdges G g (used ∪ providers)))
    {b : Batch} {s : ℤ} {t : Bool} {n : ℤ} (h : coreEarlierSite providers tag old.label k = .provider b s t n) :
    edgeSum old.label e.val ≠ n := by
  intro heq
  obtain ⟨_, _, w, hw, _, hwn, _⟩ := coreEarlierSite_provider_neighbour old hg hDisj hIndependent tag k hk h
  have hEq := old.distinct (mem_key_right.mpr he) (mem_key_left.mpr hw) (heq.trans hwn.symm)
  contradiction

end HarmoniousTrees.Compact
