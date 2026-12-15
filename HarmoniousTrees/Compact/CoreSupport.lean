module

public import HarmoniousTrees.Compact.CoreForms
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

/-! One batch variable can occur on at most four provider labels and in the
edge colours incident to those providers. -/

namespace HarmoniousTrees.Compact

open RankedAffine
open scoped BigOperators

variable {V Batch : Type*} [Fintype V] [DecidableEq V] [Fintype Batch] [DecidableEq Batch]
variable {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.Adj]

private theorem support_provider_batch {digit : Batch → ℤ} {b x : Batch} {s : ℤ} {t : Bool} {n : ℤ}
    (h : x ∈ ((EarlierSite.provider b s t n).form digit).support) : x = b := by
  by_contra hNe
  exact ((AffineForm.mem_support _ _).mp h) (by simp [EarlierSite.form, providerForm, singleAxis, hNe])

theorem coreEarlierSite_support_card (providers used : Finset V) (g : V) (tag : ProviderTags V Batch)
    (digit : Batch → ℤ) (old : V → ℤ) {B : ℕ} (b : Batch)
    (hFour : (providers.filter (fun v => tag.batch v = b)).card ≤ 4)
    (hDegree : ∀ v ∈ providers, G.degree v ≤ B) :
    ((keys (used ∪ providers) (rankedEdges G g (used ∪ providers))).filter
      (fun k => b ∈ ((coreEarlierSite providers tag old k).form digit).support)).card ≤ 4 * (B + 1) := by
  classical
  let active := providers.filter (fun v => tag.batch v = b)
  let incident (v : V) := (Finset.univ : Finset G.edgeSet).filter (fun e => v ∈ e.val)
  let edges := active.biUnion incident
  let sites := (keys (used ∪ providers) (rankedEdges G g (used ∪ providers))).filter
    (fun k => b ∈ ((coreEarlierSite providers tag old k).form digit).support)
  have hSub : sites ⊆ active.disjSum edges := by
    intro k hk
    have hs := (Finset.mem_filter.mp hk).2
    rcases k with v | e
    · by_cases hp : v ∈ providers
      · have hh : b ∈ ((tag.site v 0).form digit).support := by simpa [coreEarlierSite, hp] using hs
        have hb : b = tag.batch v := support_provider_batch hh
        exact Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨hp, hb.symm⟩)
      · simp [coreEarlierSite, hp, EarlierSite.form, AffineForm.mem_support] at hs
    · let x := e.val.out.1
      let y := e.val.out.2
      have hi (v : V) (hp : v ∈ providers) (hb : b = tag.batch v) (he : v ∈ e.val) :
          e ∈ edges := Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨hp, hb.symm⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
      by_cases hx : x ∈ providers
      · have hsite : b ∈ ((tag.site x (old y)).form digit).support := by
          simpa [coreEarlierSite, show e.val.out.1 ∈ providers from hx] using hs
        have hb : b = tag.batch x := support_provider_batch hsite
        exact Finset.inr_mem_disjSum.mpr (hi x hx hb (Sym2.out_fst_mem e.val))
      · by_cases hy : y ∈ providers
        · have hsite : b ∈ ((tag.site y (old x)).form digit).support := by
            simpa [coreEarlierSite, show e.val.out.1 ∉ providers from hx,
              show e.val.out.2 ∈ providers from hy] using hs
          have hb : b = tag.batch y := support_provider_batch hsite
          exact Finset.inr_mem_disjSum.mpr (hi y hy hb (Sym2.out_snd_mem e.val))
        · simp [coreEarlierSite, EarlierSite.form, AffineForm.mem_support,
            show e.val.out.1 ∉ providers from hx, show e.val.out.2 ∉ providers from hy] at hs
  have hIncident (v : V) : (incident v).card ≤ G.degree v := by
    rw [← G.card_incidenceFinset_eq_degree]
    apply Finset.card_le_card_of_injOn Subtype.val
    · intro e he
      exact SimpleGraph.mem_incidenceFinset.mpr (G.edge_mem_incidenceSet_iff.mpr (Finset.mem_filter.mp he).2)
    · exact Subtype.val_injective.injOn
  have hEdges : edges.card ≤ active.card * B := calc
    _ ≤ ∑ v ∈ active, (incident v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ active, B := Finset.sum_le_sum (fun v hv => (hIncident v).trans
      (hDegree v (Finset.mem_filter.mp hv).1))
    _ = _ := by simp
  calc
    sites.card ≤ (active.disjSum edges).card := Finset.card_le_card hSub
    _ = active.card + edges.card := Finset.card_disjSum _ _
    _ ≤ active.card + active.card * B := Nat.add_le_add_left hEdges _
    _ = active.card * (B + 1) := by ring
    _ ≤ 4 * (B + 1) := Nat.mul_le_mul_right _ hFour

end HarmoniousTrees.Compact
