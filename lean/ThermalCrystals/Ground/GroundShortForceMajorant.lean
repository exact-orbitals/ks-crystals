import ThermalCrystals.Ground.PhysicalGround
import ThermalCrystals.SharedWardShortPairRows

/-!
# The window majorant of the short pair force in a ground ensemble

This leaf module holds one definition, `GroundUniformShortForceMajorant`, the ground twin of
the warm Prop `UniformShortForceMajorant` (`SharedWardShortPairAssembly`). It is the short
force input of the ground signed Ward estimates (`GroundWardForce`). The statement is the
warm one term for term, with the ground law `E.configurationLaw` of a ground ensemble
`E : GroundCell M l hl` in place of the Gibbs law; no temperature enters.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace ThermalCrystals.Ground
open PhysicalBoundary SharedWard

variable {Λ : Lattice}

/-- **Ground uniform window majorant of the singular short force.** For every large supercell
and every ground ensemble there is a nonnegative function `A` on the primitive cell, bounded
in `L^(3/2)` uniformly in the supercell size, that dominates the folded expected absolute
short pair force at the tag on every window `U`:
`(1/l³) Σ_i E[ 1_U(l • x_i) |shortPairMark_i| ] ≤ ∫_U A d(cellMeasure)`, the expectation
being taken in the ground law `E.configurationLaw`. Ground twin of `UniformShortForceMajorant`;
no temperature enters. -/
def GroundUniformShortForceMajorant (M : NeutralMotif Λ) (η : NeutralSmear) : Prop :=
  ∃ C : ℝ, ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (E : GroundCell M l hl),
    ∃ A : Cell → ℝ, Measurable A ∧ (∀ y, 0 ≤ A y) ∧
      Integrable (fun y => A y ^ (3/2:ℝ)) μcell ∧ (∫ y, A y ^ (3/2:ℝ) ∂μcell) ≤ C ∧
      ∀ U, MeasurableSet U → ENNReal.ofReal ((l:ℝ)^3)⁻¹ *
        ∑ i : Fin (M.q*l^3), ∫⁻ q in (fun q : SectorConfig (M.q*l^3) => l • (q i).1) ⁻¹' U,
          ‖shortPairMark (Λ.supercell l hl) η.profile i q‖ₑ ∂E.configurationLaw ≤
        ∫⁻ y in U, ENNReal.ofReal (A y) ∂cellMeasure Λ

end ThermalCrystals.Ground
