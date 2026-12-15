module

public import HarmoniousTrees.Compact.PaletteMatchAssembly
public import HarmoniousTrees.Compact.PaletteColourBalance

@[expose] public section

/-! Attach the actual leaves after applying the reserved switches to a rounded matching. -/

namespace HarmoniousTrees.Compact

open Finset CycleTrades

variable {V I J : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {n : ℕ} [NeZero n]

theorem rainbow_of_rounded_palette_inventory (T : SimpleGraph V) [DecidableRel T.Adj]
    (hCard : Fintype.card V = n) (sites : Finset V) (label : V → ZMod n)
    (hRainbow : RainbowOn T sites label) (hAvoid : reservedColour T sites 1 label ∉ batchOldColours T sites label)
    (parent : {v : V // v ∉ sites} → sites) (hLeaf : ∀ v, IsLeafAt T v.val (parent v).val)
    (shift : I → ZMod n) (type : {v : V // v ∉ sites} → I) (hType : ∀ v, label (parent v).val = shift (type v))
    (base : List (PaletteEntry I (ZMod n))) (catalogue : List J) (cycle : J → List (Edge I (ZMod n))) (D : I → ℕ)
    (hCycle : ∀ j ∈ catalogue, MatchingTrade (cycle j) ∧ ∀ e ∈ cycle j, e.valid shift)
    (hBase : ∀ p ∈ base, p.row + shift p.type = p.colour) :
    let initial := paletteSwitch base catalogue cycle (fun _ => false)
    let rows := univ \ sites.image label
    let columns := univ.erase (reservedColour T sites 1 label) \ batchOldColours T sites label
    (initial.map PaletteEntry.row).Nodup → (initial.map PaletteEntry.colour).Nodup →
    (initial.map PaletteEntry.row).toFinset = rows → (initial.map PaletteEntry.colour).toFinset = columns →
    (∀ i, |(Nat.card {v // type v = i} : ℤ) - entryCount initial i| ≤ (D i : ℤ)) →
    (∀ d : I → ℤ, (∑ i, d i) = 0 → (∑ i, d i • shift i) = 0 → (∀ i, |d i| ≤ (D i : ℤ)) →
      ∃ select : J → Bool, ∀ i, d i = (catalogue.map fun j => if select j then
        (entryCount (tradeEntries true (cycle j)) i : ℤ) - entryCount (tradeEntries false (cycle j)) i
        else 0).sum) →
    ∃ final : V → ZMod n, IsRainbowBijection T final := by
  classical
  intro initial rows columns hRows hCols hRowSites hColSites hError hLibrary
  let pending : Set V := (sites : Set V)ᶜ
  have hp : (pendingᶜ : Set V) = (sites : Set V) := by simp [pending]
  have hMem (x : V) : x ∈ (pendingᶜ : Set V) ↔ x ∈ sites := by
    change x ∈ pendingᶜ ↔ x ∈ (sites : Set V)
    rw [hp]
  let old (v : (pendingᶜ : Set V)) := label v.val
  let parent' (v : pending) : (pendingᶜ : Set V) := ⟨(parent v).val, by rw [hp]; exact (parent v).property⟩
  have hOld : Function.Injective old ∧ HasDistinctEdgeSums (T.induce pendingᶜ) old := by
    have h := hRainbow.induced
    unfold old
    rw [hp]
    exact h
  have hValid := paletteSwitch_valid shift base catalogue cycle (fun _ => false) hBase (fun j hj => (hCycle j hj).2)
  have hSize : initial.length = Fintype.card pending := by
    have hList : ((initial.map PaletteEntry.row).toFinset).card = initial.length := by
      rw [List.toFinset_card_of_nodup hRows, List.length_map]
    have hRowCard : rows.card = n - sites.card := by
      change (univ \ sites.image label).card = _
      rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card, card_image_of_injOn hRainbow.1]
    have hPendingCard : Fintype.card pending = n - sites.card := by
      let e : pending ≃ ↥((univ : Finset V) \ sites) :=
        Equiv.subtypeEquivRight (fun x => by simp [pending])
      rw [Fintype.card_congr e, Fintype.card_coe, card_sdiff_of_subset (subset_univ _), card_univ, hCard]
    rw [← hList, hRowSites, hRowCard, hPendingCard]
  have hBalance : (initial.map PaletteEntry.colour).sum - (initial.map PaletteEntry.row).sum =
      ∑ i, Nat.card {v // type v = i} • shift i := by
    have hSum (l : List (ZMod n)) (h : l.Nodup) : (∑ x ∈ l.toFinset, x) = l.sum := by
      simpa only [List.map_id, id_eq] using List.sum_toFinset (id : ZMod n → ZMod n) h
    rw [← hSum _ hCols, ← hSum _ hRows, hRowSites, hColSites]
    exact palette_unused_balance_by_type T sites label hRainbow parent hLeaf shift type (fun v => (hType v).symm) hAvoid
  obtain ⟨hCount, hDisplacement, hSmall⟩ :=
    rounded_palette_discrepancy (V := pending) type shift initial D hValid hSize hBalance hError
  have hUnused (x : ZMod n) : x ∈ initial.map PaletteEntry.row ↔ x ∉ Set.range old := by
    rw [← List.mem_toFinset, hRowSites]
    change x ∈ univ \ sites.image label ↔ _
    simp only [mem_sdiff, mem_univ, true_and, mem_image, Set.mem_range]
    apply not_congr
    constructor
    · rintro ⟨v, hv, he⟩
      exact ⟨⟨v, by rw [hp]; exact hv⟩, he⟩
    · rintro ⟨v, he⟩
      exact ⟨v.val, (hMem v.val).mp v.property, he⟩
  have hFresh (y : ZMod n) (hy : y ∈ initial.map PaletteEntry.colour)
      (e : (T.induce pendingᶜ).edgeSet) : y ≠ edgeSum old e.val := by
    have hy' := List.mem_toFinset.mpr hy
    rw [hColSites] at hy'
    have hBlocked : y ∉ batchOldColours T sites label := (mem_sdiff.mp hy').2
    intro he
    apply hBlocked
    rw [he]
    have hUsed (edge : Sym2 (pendingᶜ : Set V)) (hab : edge ∈ (T.induce pendingᶜ).edgeSet) :
        edgeSum old edge ∈ batchOldColours T sites label := by
      induction edge using Sym2.inductionOn with
      | _ a b =>
        have ha := (hMem a.val).mp a.property
        have hb := (hMem b.val).mp b.property
        exact mem_image.mpr ⟨(a.val, b.val), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩
    exact hUsed e.val e.property
  obtain ⟨f, h⟩ := rainbow_of_switchable_palette pending parent' hLeaf old hOld.1 hOld.2 shift type hType
    base catalogue cycle D hCycle hBase hRows hCols hUnused hFresh hCount hDisplacement hSmall hLibrary
  exact ⟨f, h.1⟩

end HarmoniousTrees.Compact
