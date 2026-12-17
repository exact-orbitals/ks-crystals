import ThermalCrystals.Ground.TwoHoleTheoremMFinalRectangle

/-! # The receiver lift used by the cold contact theorem

Only the order `d+3` rectangle of the masked lifted mode is needed downstream. -/

noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport
attribute [local instance] InnerProductSpace.complexToReal

/-- Receiver derivatives of the masked lifted mode on one physical base:
the order `d+3` rectangle of `TheoremMReceiverLifts`, with the same
quantifier prefix. The realization may have its own shift. -/
def TheoremMReceiverTopLifts : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (p : (_ : M.Site) × (Fin 3 → ℤ))
    (r₀ s₀ : ℝ), TwoHoleCentreData M c p r₀ s₀ →
    ∀ (m : ℕ) (ε : ℝ), 0 < ε → ε < 1/2 →
    let R := crystalNucleus M p
    let Z := centreCharge M c
    let ζ : ℝ := M.charge p.1
    ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ →
    ∃ r > (0:ℝ), ∃ s > (0:ℝ), ∃ ρ₀ > (0:ℝ),
    ∀ (η : NeutralSmear) {ρ : ℝ}, GreenSmear ρ η.profile → ρ ≤ ρ₀ →
    ∃ Cshift : ℝ, ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ l ≥ N, ∀ (hl : 1 ≤ l) (E : GroundCell M l hl)
      (hn : 2 ≤ M.q*l^3),
      let S := Λ.supercell l hl
      have hn' : M.q*l^3 = M.q*l^3-2+2 := by omega
      ∃ (g : GreenLocalRepresentative S E.cell.green)
        (P : E.NormingExteriorForm hn' g (cellPoint S c) (cellPoint S R) (δ/2/(l:ℝ)) Cshift),
      ∀ d ≤ m, ∀ i : Fin (2*d+1),
        let u := E.twoHoleLiftedMode hn c R Z ζ d i
        TheoremMRectangle d (d+3) P.evaluation r s C (fun z =>
          E.twoHolePhysicalSmoothMask c R (8*δ) (u z))

end ThermalCrystals.Ground
