import ThermalCrystals.PhysicalCanonicalField
import ThermalCrystals.ThermalGreenLocalInput

/-! # Canonical Gibbs field bound from Euclidean Green inputs -/
noncomputable section
open MeasureTheory Set
namespace ThermalCrystals.PhysicalBoundary

/-- A single arbitrarily narrow physical smear bounds the full energy and
the nonaveraged collar energies in every canonical trace. All analytic
hypotheses concern Euclidean space and are independent of the motif,
the supercell and the quantum states. -/
theorem physical_canonical_field_of_weyl {Λ : Lattice} (M : NeutralMotif Λ) {d : ℝ} (hd : 0 < d)
    (hN : NewtonEnclosedMassLaw) (hP : NewtonPotentialPoisson) (hW : HarmonicWeylLaw) :
    ∃ (η : NeutralSmear) (a : ℝ), GreenSmear a η.profile ∧ 4*a < d ∧
      ∀ β : ℝ, 0 < β → ∀ shift : (∀ l : ℕ, 1 ≤ l → ℝ),
      (∃ C : ℝ, ∀ l (hl : 1 ≤ l) (B : GibbsCell M β l hl),
        (∫ θ, B.expectedFieldSquare η θ ∂cellMeasure (Λ.supercell l hl))/(8*Real.pi) ≤ C*(l:ℝ)^3) ∧
        ∀ O : Set Phys, IsCompact O → UniformGibbsCollarEnergy Λ M β η O :=
  physical_canonical_field M hd hN hP (green_off_pole_of_weyl hW hP)

end ThermalCrystals.PhysicalBoundary
