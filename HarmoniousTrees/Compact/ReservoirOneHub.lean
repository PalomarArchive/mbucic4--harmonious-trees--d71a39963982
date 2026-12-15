module

public import HarmoniousTrees.Compact.ReservoirWidth
public import HarmoniousTrees.Compact.ReservoirFinish

@[expose] public section

/-! Reduce the single-hub reservoir labelling modulo the full order and
complete it with the direct leaves of the zero hub. -/

namespace HarmoniousTrees.Compact.PreparedReservoirModel

open ReservoirCoreSetup ReservoirCoreSetup.RequestSeed

variable {V U : Type*} [Fintype V] [DecidableEq V] [DecidableEq U] {G : SimpleGraph V} {T : SimpleGraph U}
  [Finite U] [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B M : ℕ} {guard : ℤ}
variable {available : V → Finset U}
variable (model : PreparedReservoirModel O hTree hubs candidates hubLabel available I B Q M guard)

include model in
theorem reservoir_single_hub_rainbow (iso : G ≃g T.induce (skeletonVertices T)) (hT : T.Connected)
    (hg : g ∈ hubs) (hOnly : ∀ u ∈ hubs, u = g) (hZero : hubLabel g = 0)
    (hQ : 0 < Q) (hB : 100 ≤ B) (hM : 0 < M) (hMQ : M ≤ Q) (hGuard : 0 < guard)
    (h₁ : hubs.card ≤ I) (h₂ : 3 * B + 70 ≤ I) (hMass : 0 < I / B)
    (hSize : 2 * (16 * B + 24) * 27 * I ≤ Q) {K : ℕ} (hScale : Q = K * I)
    (ambientAvailable : U → Finset U) (hAmbient : ∀ v, ambientAvailable (iso v).val = available v)
    (hGraphLeaves : ∀ u w, w ∈ ambientAvailable u → IsLeafAt T w u)
    (hAvailable : ∀ v w, w ∈ available v ↔ IsLeafAt T w (iso v).val)
    (hOutside : ∀ v w, w ∈ available v → w ∉ skeletonVertices T)
    (owner : U → V) (hOwner : ∀ v w, w ∈ available v → owner w = v)
    (hLeaves : ∀ v ∈ candidates, 4 * B ≤ (available v).card) {n : ℕ} [NeZero n] (hCard : Nat.card U = n)
    (guardCap : ℕ) (hGuardCap : guard ≤ guardCap)
    (hSpan : reservoirSpanCoefficient B K hubs.card 0 guardCap * Nat.card ((allHubLeaves available hubs)ᶜ : Set U) < n) :
    ∃ full : U → ZMod n, IsRainbowBijection T full := by
  classical
  have hNoGuards : guardDemands model = 0 := by
    rw [guardDemands, single_hub_no_guards model.core model.seed hg hOnly hQ model.antitone, mul_zero]
  have hHubCap (v : V) (hv : v ∈ hubs) : hubLabel v ≤ (0 : ℕ) := by rw [hOnly v hv, hZero]; norm_num
  obtain ⟨chosen, _, hSelectedHub, least, hLeast, label, hInj, hSums, hLabels, hBounds, hBalance⟩ :=
    exists_reservoir_integer_labelling model iso hT hg hQ hB hM hMQ hGuard h₁ h₂ hMass hSize hScale
      ambientAvailable hAmbient hGraphLeaves hAvailable hOutside owner hOwner g hg
      (fun i => ((Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)) hNoGuards).elim) 0 hHubCap hLeaves (by rw [hNoGuards]; exact Nat.zero_le _)
  let excluded := unusedHubLeaves (hubs := hubs) (available := available) chosen
  have hExcluded : excluded = leafNeighbours T (iso g).val := by
    apply unusedHubLeaves_eq_single iso chosen hg hOnly hAvailable
    intro d hd
    have hw := hOwner g (chosen d) hd
    obtain ⟨i, _⟩ := (hSelectedHub (chosen d)).mp ⟨⟨d, rfl⟩, hw.symm ▸ hg⟩
    exact (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)) hNoGuards
  obtain ⟨hg', hgVal⟩ := hLabels g hg
  let hub : (excludedᶜ : Set U) := ⟨(iso g).val, hg'⟩
  have hZeroLeaves (v : excluded) : IsLeafAt T v.val hub.val := hExcluded.subset v.property
  let hi : ℤ := max (45 * (Q : ℤ)) (1 + 2 * Nat.card (excludedᶜ : Set U) + 13 * (Q : ℤ))
  have ht := (reservoir_width_linear model iso hg owner hOwner hOutside hScale 0 guardCap hGuardCap chosen hSelectedHub hLeast).2
  have hSpan' : hi - least < (n : ℤ) := ht.trans_lt (by exact_mod_cast hSpan)
  exact rainbow_of_reservoir_single_hub hCard excluded hub hZeroLeaves label (hgVal.trans hZero) hInj hSums
    hBounds hSpan' hBalance

end HarmoniousTrees.Compact.PreparedReservoirModel
