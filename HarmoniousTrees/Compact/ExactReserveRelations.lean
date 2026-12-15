module

public import HarmoniousTrees.Compact.ExactCubeLayout
public import HarmoniousTrees.Compact.ExactRelationTable

@[expose] public section

/-! A single signed relation library serves every balanced subset of the reserve. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

open DenseExact HallPaige CubeTransfers

noncomputable section

variable {n : ℕ} [NeZero n]

structure ReserveRelationLibrary (R : Triple (ZMod n)) where
  d : ℕ
  place : taggedVertices R ↪ Cube d
  value : Cube d → Charge (ZMod n)
  bounded_size : Fintype.card (Cube d) ≤ 2*(taggedVertices R).card
  input_value : ∀ v : taggedVertices R, value (place v) = vertexCharge v.val
  empty_value : ∀ x ∉ Set.range place, value x = 0

def ReserveRelationLibrary.label {R : Triple (ZMod n)} (L : ReserveRelationLibrary R) (x : Cube L.d) : ZMod n :=
  (L.value x).1

def ReserveRelationLibrary.coordinate {R : Triple (ZMod n)} (L : ReserveRelationLibrary R)
    (x : Cube L.d) (i : Fin 2) : ℤ :=
  ![(L.value x).2.1,(L.value x).2.2] i

theorem ReserveRelationLibrary.coordinate_bound {R : Triple (ZMod n)} (L : ReserveRelationLibrary R) (x : Cube L.d) (i : Fin 2) :
    |L.coordinate x i| ≤ 1 := by
  by_cases h : x ∈ Set.range L.place
  · obtain ⟨⟨⟨j,y⟩,hy⟩,rfl⟩ := h
    change |![((L.value (L.place ⟨(j,y),hy⟩)).2.1),((L.value (L.place ⟨(j,y),hy⟩)).2.2)] i| ≤ 1
    rw [L.input_value]
    fin_cases i <;> fin_cases j <;> norm_num [vertexCharge]
  · rw [ReserveRelationLibrary.coordinate,L.empty_value x h]
    fin_cases i <;> norm_num

/-- There is one library for the entire reserve. Every balanced subset selects
a sublist whose inputs are precisely that subset and whose formal sum contains
no auxiliary terms. -/
theorem exists_relation_library_for_reserve (R : Triple (ZMod n))
    (hNonempty : 0 < (taggedVertices R).card) {b : ℕ} (hb : n < 2^b) :
    ∃ L : ReserveRelationLibrary R,
      ∀ S : Triple (ZMod n), BalancedZero S → (∀ i, S i ⊆ R i) →
        ∃ chosen : Finset (Σ row : ExactRelationRow L.d b (Fin 2), Fin (exactRowCapacity row) × Bool),
          (∀ token ∈ chosen, ∀ x, token.1 = Sum.inl x →
            (∃ v : taggedVertices R, v.val ∈ taggedVertices S ∧ L.place v=x) ∧ token.2.2=true) ∧
          (∀ v : taggedVertices R, v.val ∈ taggedVertices S →
            ∃ token ∈ chosen, token.1=Sum.inl (L.place v)) ∧
          ∀ (input : Cube L.d → ℤ) (digits : ℕ → Cube L.d → ℤ) (coords : Fin 2 → Cube L.d → ℤ),
            (∑ token ∈ chosen, signedValue token.2.2
              (exactRowValue L.label L.coordinate input digits coords token.1)) =
            ∑ v ∈ (univ : Finset (taggedVertices R)).filter (fun v => v.val ∈ taggedVertices S),
              input (L.place v) := by
  classical
  obtain ⟨d,place,value,hSize,hValue,hEmpty,hChoose⟩ := exists_reserve_cube R hNonempty
  let L : ReserveRelationLibrary R := ⟨d,place,value,hSize,hValue,hEmpty⟩
  refine ⟨L,fun S hBal hSub => ?_⟩
  obtain ⟨r,hr,hZero⟩ := hChoose S hBal hSub
  have hCyclic : ∑ x, (r x : ZMod n)*L.label x = 0 := by
    have h := congrArg Prod.fst hZero
    rw [Prod.fst_sum] at h
    change (∑ x, r x • L.label x) = 0 at h
    simpa only [zsmul_eq_mul] using h
  have hInt (i : Fin 2) : ∑ x, r x*L.coordinate x i = 0 := by
    have h := congrArg Prod.snd hZero
    rw [Prod.snd_sum] at h
    fin_cases i
    · have hh := congrArg Prod.fst h
      rw [Prod.fst_sum] at hh
      change (∑ x : Cube d, r x • (value x).2.1) = 0 at hh
      change (∑ x : Cube d, r x*(value x).2.1) = 0
      simpa only [zsmul_eq_mul,Int.cast_id] using hh
    · have hh := congrArg Prod.snd h
      rw [Prod.snd_sum] at hh
      change (∑ x : Cube d, r x • (value x).2.2) = 0 at hh
      change (∑ x : Cube d, r x*(value x).2.2) = 0
      simpa only [zsmul_eq_mul,Int.cast_id] using hh
  obtain ⟨chosen,hHas,hAll,hSum⟩ := exact_relation_table_for_selection hb L.label L.coordinate r
    (fun x => (hr x).2) L.coordinate_bound hCyclic hInt
  refine ⟨chosen,?_ ,?_ ,?_⟩
  · intro token ht x he
    obtain ⟨hR,hPos⟩ := hHas token ht x he
    exact ⟨(hr x).1.mp hR,hPos⟩
  · intro v hv
    exact hAll (L.place v) ((hr _).1.mpr ⟨v,hv,rfl⟩)
  · intro input digits coords
    let selected := (univ : Finset (taggedVertices R)).filter (fun v => v.val ∈ taggedVertices S)
    have hWeight (x : Cube d) : r x*input x = if x ∈ selected.image place then input x else 0 := by
      by_cases hx : x ∈ selected.image place
      · obtain ⟨v,hv,he⟩ := mem_image.mp hx
        simp [hx,(hr x).1.mpr ⟨v,(mem_filter.mp hv).2,he⟩]
      · have hNo : r x ≠ 1 := by
          intro hR
          obtain ⟨v,hv,he⟩ := (hr x).1.mp hR
          exact hx (mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩,he⟩)
        simp [hx,((hr x).2.resolve_right hNo)]
    rw [hSum]
    change (∑ x : Cube d, r x*input x) = _
    simp_rw [hWeight]
    rw [← sum_filter,show (univ.filter (fun x => x ∈ selected.image place)) = selected.image place by ext x; simp,
      sum_image place.injective.injOn]

end

end HarmoniousTrees.CompactDense
