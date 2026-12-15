module

public import HarmoniousTrees.Compact.ProviderExtensions
public import Mathlib.Data.List.FinRange

@[expose] public section

/-! Enumerate every leftover provider reserve as a pair of opposite
shifts. This supplies the provider contribution to terminal two-cycles. -/

namespace HarmoniousTrees.Compact.ProviderOpposite

open scoped List

variable {V Batch W : Type*} [DecidableEq V] [DecidableEq Batch] [Fintype Batch] [Nonempty Batch]
variable {providers : Finset V} (slots : providers ≃ (Batch × Bool) × Bool)

theorem all_paired_reserve_values (remaining : providers → Finset W)
    (hSame : ∀ v, (remaining v).card = (remaining (opposite slots v)).card)
    (old : V → ℤ) (digit values : Batch → ℤ) (maximum : ℤ)
    (hPos : ∀ k : Batch × Bool, let v := slots.symm (k, false)
      0 < coreLabel providers (ProviderTags.fromSlots slots) old digit values v.val ∧
        coreLabel providers (ProviderTags.fromSlots slots) old digit values v.val ≤ maximum) :
    let label := coreLabel providers (ProviderTags.fromSlots slots) old digit values
    ∃ pairs : List ℤ, (∀ a ∈ pairs, 0 < a ∧ a ≤ maximum) ∧
      ((Finset.univ : Finset providers).toList.flatMap (fun v => (remaining v).toList.map (fun _ => label v.val))).Perm
        (pairs.flatMap (fun a => [a, -a])) := by
  classical
  intro label
  let keys := (Finset.univ : Finset (Batch × Bool)).toList
  let pos (k : Batch × Bool) := slots.symm (k, false)
  let neg (k : Batch × Bool) := slots.symm (k, true)
  let shifts (v : providers) := (remaining v).toList.map (fun _ => label v.val)
  let perPair (k : Batch × Bool) := List.replicate (remaining (pos k)).card (label (pos k).val)
  let pairs := keys.flatMap perPair
  refine ⟨pairs, ?_, ?_⟩
  · intro a ha
    obtain ⟨k, _, ha⟩ := List.mem_flatMap.mp ha
    rw [(List.mem_replicate.mp ha).2]
    exact hPos k
  have hKeys : (keys.flatMap (fun k => [pos k, neg k])).Perm (Finset.univ : Finset providers).toList := by
    have hPairs : (keys.flatMap (fun k => [pos k, neg k])).Nodup := by
      have h := (Finset.nodup_toList (Finset.univ : Finset (Batch × Bool))).product (l₂ := [false, true]) (by decide)
      have hMapped := h.map slots.symm.injective
      simpa only [keys, SProd.sprod, List.product, List.map_flatMap, List.map_cons, List.map_nil, pos, neg] using hMapped
    refine (List.perm_ext_iff_of_nodup hPairs (Finset.nodup_toList _)).mpr (fun v => iff_of_true ?_ (Finset.mem_toList.mpr (Finset.mem_univ _)))
    let s := slots v
    have hv : slots.symm (s.1, s.2) = v := slots.symm_apply_apply v
    refine List.mem_flatMap.mpr ⟨s.1, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
    cases he : s.2
    · exact List.mem_cons.mpr (Or.inl (by simpa only [he, pos] using hv.symm))
    · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (by simpa only [he, neg] using hv.symm))))
  have hOpp (k : Batch × Bool) : opposite slots (pos k) = neg k := by simp [opposite, pos, neg]
  have hLocal (k : Batch × Bool) : (shifts (pos k) ++ shifts (neg k)).Perm ((perPair k).flatMap (fun a => [a, -a])) := by
    have h := paired_reserve_values slots remaining hSame old digit values (pos k)
    rw [hOpp k] at h
    change (shifts (pos k) ++ shifts (neg k)).Perm ((List.replicate (remaining (pos k)).card [label (pos k).val, -label (pos k).val]).flatten) at h
    have hRep (n : ℕ) (a : ℤ) : (List.replicate n [a, -a]).flatten = (List.replicate n a).flatMap (fun a => [a, -a]) := by
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, ih]
    simpa only [perPair, hRep] using h
  refine (hKeys.symm.flatMap_right shifts).trans ?_
  simp only [pairs, List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact List.Perm.flatMap_left _ (fun k _ => hLocal k)

end HarmoniousTrees.Compact.ProviderOpposite
