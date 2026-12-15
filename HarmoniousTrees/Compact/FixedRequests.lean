module

public import HarmoniousTrees.Compact.FixedRows
public import HarmoniousTrees.Compact.PreparedRepair
public import HarmoniousTrees.Compact.HeavyRequest

@[expose] public section

/-! Turn the initial ranked edges and the unmatched heavy-leaf chain into
the repair claims that share the same protected colour table. -/

namespace HarmoniousTrees.Compact

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

namespace RepairClaim

def single (P : PartialRows parent root) (v : V) (hv : v ∈ P.temporary)
    (hp : parent v ∈ P.used) : RepairClaim P where
  edges := {v}
  output := P.value v+P.value (parent v)
  input := P.value v
  virtual := fun _ he => (Finset.mem_singleton.mp he).symm ▸ hv
  parents := fun _ he => (Finset.mem_singleton.mp he).symm ▸ hp
  replaces := by
    have hKeys : P.children.filter (fun x => decide (x ∈ ({v} : Finset V))) = [v] := by
      let xs := P.children.filter (fun x => decide (x ∈ ({v} : Finset V)))
      have hPerm : xs.Perm [v] := by
        apply (List.perm_ext_iff_of_nodup ((P.keys_nodup.filter _).filter _) (by simp)).mpr
        intro x
        simp only [List.mem_filter,decide_eq_true_eq,Finset.mem_singleton,
          List.mem_singleton]
        have h := P.temporary_used v hv
        exact ⟨And.right,fun e => ⟨e.symm ▸ h,e⟩⟩
      have hLen : xs.length = 1 := by simpa using hPerm.length_eq
      obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp hLen
      rw [hx] at hPerm
      change xs = [v]
      rw [hx,List.perm_singleton.mp hPerm]
    rw [hKeys]
    simp only [List.map_cons,List.map_nil,PartialRows.colour,ite_eq_left hv]
    exact List.Perm.swap _ _ []

end RepairClaim

namespace FixedRepair

open RankedAffine

variable {G : SimpleGraph V} [Fintype G.edgeSet] {child : G.edgeSet → V}
  {hubs fixed : Finset V}

theorem fixedRows_temporary (R : RankedPartial root child hubs fixed ∅)
    (hRoot : root ∈ fixed) (v : V) :
    v ∈ (fixedRows R hRoot parent).temporary ↔ v ∈ fixed ∧ v ≠ root := by
  change v ∈ (fixedRows R hRoot parent).used.toFinset.erase root ↔ _
  rw [Finset.mem_erase,List.mem_toFinset,fixedRows_used]
  exact and_comm

def sites (parent : V → V) (root : V) (fixed : Finset V) : Finset V :=
  fixed.filter (fun v => v ≠ root ∧ parent v ∈ fixed ∧ parent v ≠ root)

noncomputable def claim (R : RankedPartial root child hubs fixed ∅) (hRoot : root ∈ fixed)
    (v : sites parent root fixed) : RepairClaim (fixedRows R hRoot parent) := by
  obtain ⟨hV,hn,hP,_⟩ := Finset.mem_filter.mp v.property
  exact RepairClaim.single _ v.val ((fixedRows_temporary R hRoot v.val).mpr ⟨hV,hn⟩)
    ((fixedRows_used R hRoot parent _).mpr hP)

theorem claim_output (R : RankedPartial root child hubs fixed ∅)
    (hRoot : root ∈ fixed) (O : RootedOrientation G root)
    (hParent : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v) (v : sites parent root fixed) :
    (claim (parent := parent) R hRoot v).output =
      edgeSum R.label (O.edgeFromChild ⟨v.val,((Finset.mem_filter.mp v.property).2).1⟩).val := by
  obtain ⟨hv,hn,hp,_⟩ := Finset.mem_filter.mp v.property
  change (fixedRows R hRoot parent).value v.val +
    (fixedRows R hRoot parent).value (parent v.val) = _
  rw [fixedRows_value _ _ _ hv,fixedRows_value _ _ _ hp]
  change R.label v.val+R.label (parent v.val) = R.label v.val+R.label (O.parent ⟨v.val,hn⟩)
  rw [hParent ⟨v.val,hn⟩]

theorem claim_ranked_edge (O : RootedOrientation G root)
    (hParent : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v) (v : sites parent root fixed) :
    O.edgeFromChild ⟨v.val,((Finset.mem_filter.mp v.property).2).1⟩ ∈ rankedEdges G root fixed := by
  obtain ⟨hv,hn,hp,hp₀⟩ := Finset.mem_filter.mp v.property
  exact fixed_parent_edge_mem O ⟨v.val,hn⟩ hv
    (hParent ⟨v.val,hn⟩ ▸ hp) (hParent ⟨v.val,hn⟩ ▸ hp₀)

theorem outputs_injective (R : RankedPartial root child hubs fixed ∅)
    (hRoot : root ∈ fixed) (O : RootedOrientation G root)
    (hParent : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v) :
    Function.Injective (fun v : sites parent root fixed => (claim (parent := parent) R hRoot v).output) := by
  intro v w h
  change (claim (parent := parent) R hRoot v).output = (claim (parent := parent) R hRoot w).output at h
  rw [claim_output R hRoot O hParent,claim_output R hRoot O hParent] at h
  have he := fixed_request_colour_injective R (claim_ranked_edge O hParent v)
    (claim_ranked_edge O hParent w) h
  exact Subtype.ext (congrArg (fun a : {v : V // v ≠ root} => a.val) (O.edgeFromChild_injective he))

theorem output_fresh (R : RankedPartial root child hubs fixed ∅)
    (hRoot : root ∈ fixed) (O : RootedOrientation G root)
    (hParent : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v) (v : sites parent root fixed) :
    (claim (parent := parent) R hRoot v).output ∉ (fixedRows R hRoot parent).rows.map Prod.snd := by
  rw [claim_output R hRoot O hParent]
  rintro h
  rw [← map_rowLabel (fixedRows R hRoot parent).keys_nodup] at h
  obtain ⟨w,hw,hLabel⟩ := List.mem_map.mp h
  have hw' := (fixedRows_used R hRoot parent w).mp hw
  exact fixed_request_not_label R (claim_ranked_edge O hParent v) hw'
    (hLabel.symm.trans (fixedRows_value R hRoot parent hw'))

theorem output_bounds (R : RankedPartial root child hubs fixed ∅)
    (hRoot : root ∈ fixed) {C : ℤ} (hC : ∀ v ∈ fixed, |R.label v| ≤ C)
    (v : sites parent root fixed) :
    |(claim (parent := parent) R hRoot v).output| ≤ 2*C := by
  obtain ⟨hv,_,hp,_⟩ := Finset.mem_filter.mp v.property
  change |(fixedRows R hRoot parent).value v.val +
    (fixedRows R hRoot parent).value (parent v.val)| ≤ _
  rw [fixedRows_value _ _ _ hv,fixedRows_value _ _ _ hp]
  have hh := abs_add_le (R.label v.val) (R.label (parent v.val))
  linarith [hC v.val hv,hC (parent v.val) hp]

end FixedRepair
end HarmoniousTrees.Compact
