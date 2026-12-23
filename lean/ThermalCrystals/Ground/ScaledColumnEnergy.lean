module

public import ThermalCrystals.Ground.PeriodizedColumnWeak

/-!
# The rescaled column of a ground sequence
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Ground

local notation "μ" => degreeGaussianMeasure
variable {Λ : Lattice} {M : NeutralMotif Λ}

/-- The rescaled column of a member of a ground sequence has unit Gaussian mass, a weak gradient in
Gaussian `L²`, and Gaussian Dirichlet integral equal to the frequency minus the normalized stress.
-/
theorem GroundSequence.scaledColumn_energy (G : GroundSequence M)
    (c : Phys) (j : ℕ) {r : ℝ} (hr : 0 < r) :
    MemLp ((G.ensemble j).scaledColumn c r) 2 μ ∧
    (∫ x : Phys, ‖(G.ensemble j).scaledColumn c r x‖ ^ 2 ∂μ) = 1 ∧
    HasHilbertWeakGradient ((G.ensemble j).scaledColumn c r)
      ((G.ensemble j).scaledColumnGradient c r) ∧
    (∀ k, MemLp ((G.ensemble j).scaledColumnGradient c r k) 2 μ) ∧
    (∑ k, ∫ x : Phys, ‖(G.ensemble j).scaledColumnGradient c r k x‖ ^ 2 ∂μ) =
      G.freq c j r - (2 * r ^ 2 / G.mass c j r) *
        ∫ x : Phys, gaussKernel r x *
          (Λ.supercell (G.size j) (G.size_pos j)).lift (G.ensemble j).rellichStress (c + x) := by
  let E := G.ensemble j
  obtain ⟨hm, hnorm⟩ := E.scaledColumn_unitGaussian c hr
  obtain ⟨hgrad, henergy⟩ := E.scaledColumnGradient_gaussianEnergy c hr
  exact ⟨hm, hnorm, E.scaledColumn_weakGradient c hr, hgrad, henergy⟩

end ThermalCrystals.Ground
