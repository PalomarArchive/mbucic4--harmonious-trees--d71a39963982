module

public import HarmoniousTrees.Compact.AffineChoices
public import HarmoniousTrees.Compact.CyclicFibres

@[expose] public section

/-! Sequentially complete local membership requests and avoid affine equalities. -/

namespace HarmoniousTrees.CompactDense

open Finset Compact
open scoped BigOperators Classical

variable {X A J E : Type*} [Fintype X] [DecidableEq X] [DecidableEq A]
  [DecidableEq J] [DecidableEq E]

/-- At each step the supplied choices satisfy the newly completed requests.
The fibre bounds let us choose among them while avoiding all completed tests. -/
theorem exists_repairing_local_requests [Nonempty A]
    (requests : Finset J) (tests : Finset E)
    (requestSupport : J → Finset X) (testSupport : E → Finset X)
    (good : J → (X → A) → Prop) (bad : E → (X → A) → Prop)
    (budget : E → X → ℕ)
    (hGoodLocal : ∀ j ∈ requests, ∀ a b, (∀ x ∈ requestSupport j, a x = b x) → (good j a ↔ good j b))
    (hBadLocal : ∀ e ∈ tests, ∀ a b, (∀ x ∈ testSupport e, a x = b x) → (bad e a ↔ bad e b))
    (hGoodEmpty : ∀ j ∈ requests, requestSupport j = ∅ → ∀ a, good j a)
    (hBadEmpty : ∀ e ∈ tests, testSupport e = ∅ → ∀ a, ¬bad e a)
    (hFibre : ∀ e ∈ tests, ∀ x ∈ testSupport e, ∀ a (choices : Finset A),
      (choices.filter (fun z => bad e (Function.update a x z))).card ≤ budget e x)
    (hSupply : ∀ (chosen : Finset X) (x : X) (a : X → A), x ∉ chosen →
      (∀ e ∈ tests, testSupport e ⊆ chosen → ¬bad e a) →
      ∃ choices : Finset A,
        (∑ e ∈ tests.filter (fun e => x ∈ testSupport e), budget e x) < choices.card ∧
        ∀ z ∈ choices, ∀ j ∈ requests, x ∈ requestSupport j →
          requestSupport j ⊆ insert x chosen → good j (Function.update a x z)) :
    ∃ a : X → A, (∀ j ∈ requests, good j a) ∧ ∀ e ∈ tests, ¬bad e a := by
  classical
  have hPartial (chosen : Finset X) : ∃ a : X → A,
      (∀ j ∈ requests, requestSupport j ⊆ chosen → good j a) ∧
      ∀ e ∈ tests, testSupport e ⊆ chosen → ¬bad e a := by
    induction chosen using Finset.induction_on with
    | empty =>
      let a : X → A := fun _ => Classical.choice inferInstance
      exact ⟨a, fun j hj hs => hGoodEmpty j hj (subset_empty.mp hs) a,
        fun e he hs => hBadEmpty e he (subset_empty.mp hs) a⟩
    | @insert x chosen hx ih =>
      obtain ⟨a, ha, hAvoid⟩ := ih
      obtain ⟨choices, hChoices, hFinish⟩ := hSupply chosen x a hx hAvoid
      let incident := tests.filter (fun e => x ∈ testSupport e)
      let fails (e : E) := choices.filter (fun z => bad e (Function.update a x z))
      let forbidden := incident.biUnion fails
      have hCount : forbidden.card < choices.card := by
        apply card_biUnion_le.trans_lt
        apply LE.le.trans_lt _ hChoices
        exact sum_le_sum (fun e he => hFibre e (mem_filter.mp he).1 x (mem_filter.mp he).2 a choices)
      have hPick : ∃ z ∈ choices, z ∉ forbidden := by
        by_contra! h
        exact (not_le_of_gt hCount) (card_le_card h)
      obtain ⟨z, hz, hFree⟩ := hPick
      let next := Function.update a x z
      have hUnchanged {support : Finset X} (hs : x ∉ support) :
          ∀ y ∈ support, next y = a y := by
        intro y hy
        exact Function.update_of_ne (fun h : y = x => hs (h ▸ hy)) _ _
      have hPrior {support : Finset X} (hs : support ⊆ insert x chosen) (hx : x ∉ support) :
          support ⊆ chosen := fun y hy =>
        (mem_insert.mp (hs hy)).resolve_left (fun h : y = x => hx (h ▸ hy))
      refine ⟨next, ?_, ?_⟩
      · intro j hj hs
        by_cases h : x ∈ requestSupport j
        · exact hFinish z hz j hj h hs
        · exact (hGoodLocal j hj next a (hUnchanged h)).mpr (ha j hj (hPrior hs h))
      · intro e he hs hBad
        by_cases h : x ∈ testSupport e
        · exact hFree (mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨he,h⟩, mem_filter.mpr ⟨hz,hBad⟩⟩)
        · exact hAvoid e he (hPrior hs h) ((hBadLocal e he next a (hUnchanged h)).mp hBad)
  obtain ⟨a, ha, hAvoid⟩ := hPartial univ
  exact ⟨a, fun j hj => ha j hj (subset_univ _), fun e he => hAvoid e he (subset_univ _)⟩

variable {n : ℕ} [NeZero n]

/-- For a cyclic affine form, a nonzero integer slope bounds the fibre over any
target even when the modulus is composite. -/
theorem affine_update_fibre_card_le (form : AffineForm X (ZMod n)) (a : X → ZMod n)
    (x : X) (choices : Finset (ZMod n)) (target : ZMod n) {k : ℤ}
    (hk : k ≠ 0) (hCoeff : form.coeff x = k) :
    (choices.filter (fun z => form.eval (Function.update a x z) = target)).card ≤ k.natAbs := by
  classical
  let offset := form.constant + ∑ y ∈ univ.erase x, form.coeff y * a y
  have hEval (z : ZMod n) :
      form.eval (Function.update a x z) = (k : ZMod n) * z + offset := by
    unfold AffineForm.eval
    rw [← sum_erase_add _ _ (mem_univ x), Function.update_self, hCoeff, ← add_assoc, add_comm]
    dsimp only [offset]
    congr 2
    apply sum_congr rfl
    intro y hy
    rw [Function.update_of_ne (mem_erase.mp hy).1]
  apply LE.le.trans (card_le_card (s := choices.filter _) (t := univ.filter
    (fun z => (k : ZMod n) * z + offset = target)) ?_) (int_affine_fibre_card_le hk offset target)
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _, (hEval z).symm.trans (mem_filter.mp hz).2⟩

end HarmoniousTrees.CompactDense
