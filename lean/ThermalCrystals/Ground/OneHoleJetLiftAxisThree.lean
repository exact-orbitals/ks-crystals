import ThermalCrystals.Ground.OneHoleJetLiftLocalThree

/-! # Three unprojected tag derivatives at the fixed physical centre -/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

theorem oneHole_axis_three {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ_c ∧ r ≤ r_obs/4 ∧ ∀ p q m : ℕ,
      ∃ (B : ℝ) (L : ℕ), 0 ≤ B ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l → ∀ E : GroundCell M l hl,
        let S := Λ.supercell l hl
        let n := spectators M l
        let z := cellPoint S c
        let W := E.oneHoleWeightRep η hη c r_obs p q
        let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W (m+4)).restrictScalars ℝ
        let b := oneHoleSmoothMask S n z (δ / 4 / (l : ℝ))
        ∃ v : Column 3 (ColumnSpace S n), OneHolePhysicalThree v B ∧
          ∀ᵐ x ∂volume, x ∈ ball 0 r → v x = K (cuspGauge Z x • b (E.chartColumn c x)) := by
  obtain ⟨s,hs,hsc,hso,localThree⟩ := oneHole_tag_local_three M c hc hδ η hη hr hfit hclear
  have small : s / 2 < s := half_lt_self hs
  exact ⟨s / 2, half_pos hs, small.le.trans hsc, small.le.trans hso,
    localThree s hs le_rfl (s / 2) (half_pos hs) small⟩

end ThermalCrystals.Ground
