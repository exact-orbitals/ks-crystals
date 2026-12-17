import ThermalCrystals.Ground.OneHoleFieldChart
import ThermalCrystals.Ground.FieldWeightedJetStatements

/-! # Independent observation centres for the one-hole trace

The receiver, the smooth mask and the reinserted particle stay at `c`.
Only the observation patch moves. The same smear and radius serve the
translated field estimate in Statement (2) and the field input to GT.
-/

noncomputable section

open MeasureTheory Metric
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary GateKinetic Transport FieldWeightedJets

/-- Chart input used at order `A = k + 3`. The weight is one plus the energy of
the full smeared charge with the tag frozen at `c`, observed at any `y`.
No count weight is needed for the transfer. -/
def oneHole_independent_chart_weighted_mass_statement : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ),
    OneHoleCentre M c ρ_c Z → 0 < δ → ∀ (A : ℕ) (r_cap : ℝ), 0 < r_cap →
      ∃ (η : NeutralSmear) (δ_sm r_η b : ℝ),
        GreenSmear r_η η.profile ∧ 0 < δ_sm ∧
        (∀ n : Fin 3 → ℤ, n ≠ 0 → 8 * δ_sm < ‖fromCoord Λ (fun i => (n i : ℝ))‖) ∧
        2 * r_η ≤ δ_sm ∧ 0 < b ∧ 4 * r_η ≤ b ∧ b ≤ oneHolePhysRadius Λ δ ∧
        r_η ≤ r_cap ∧
        ∀ R : ℝ, 0 < R → ∃ (C : ℝ) (L₀ : ℕ), 0 ≤ C ∧
          ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (y : Phys),
            let S := Λ.supercell l hl
            let n := spectators M l
            let mask := oneHoleSmoothMask S n (cellPoint S c) (δ / (l : ℝ))
            (∫⁻ x in ball (0 : Phys) R, ∫⁻ p,
              ENNReal.ofReal (oneHolePatchWeight E η b y (OneHoleField.joined M hl c p) ^ A) *
              ENNReal.ofReal (‖mask (E.chartColumn c x) p‖ ^ 2) ∂columnMeasure S n) ≤
              ENNReal.ofReal C

/-- The field component of `JetPatchMomentInputs` with the geometry required by GT.
For Statement (2) take `v₀ = y_fld - c` and translate the integration variable. -/
def oneHole_restored_field_small_smear_statement : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ),
    OneHoleCentre M c ρ_c Z → 0 < δ → ∀ (k : ℕ) (r_cap : ℝ), 0 < r_cap →
      ∃ (η : NeutralSmear) (δ_sm r_η b C_fld : ℝ) (L₀ : ℕ),
        GreenSmear r_η η.profile ∧ 0 < δ_sm ∧
        (∀ n : Fin 3 → ℤ, n ≠ 0 → 8 * δ_sm < ‖fromCoord Λ (fun i => (n i : ℝ))‖) ∧
        2 * r_η ≤ δ_sm ∧ 0 < b ∧ 4 * r_η ≤ b ∧ b ≤ oneHolePhysRadius Λ δ ∧
        r_η ≤ r_cap ∧ 0 ≤ C_fld ∧
        ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1)),
          let S := Λ.supercell l hl
          let z := oneHoleMaskedTrace E c Z δ k a
          ∀ v₀ : Phys,
            (∫⁻ x, ENNReal.ofReal (WardShell.fieldEnergy (closedBall v₀ b)
                (smearChart S E.cell.green η (chargeList M hl x) (toCoord S c)))
              ∂jetTagConfigLaw S (particles_succ M hl) (cellPoint S c) z) ≤
              ENNReal.ofReal C_fld

end ThermalCrystals.Ground
