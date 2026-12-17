import ThermalCrystals.Ground.GenericAngularPhysicalEstimate
import ThermalCrystals.Ground.GenericAngularWeightedProjection

/-! # Paying the GE transverse cutoff on the padded preceding angular degree -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Ground.ColumnEngine
variable {H Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q] {n : ℕ}
local notation "μ" => (volume : Measure Phys)

namespace AngularEnergySection
variable {A : AngularEnergyFibre H Q n} {k : ℕ} {ε δ : ℝ}

/-- The x-inverse energy in the actual preceding section equals its radial mass
with the same cutoff and regularization, including the physical 1/r². -/
theorem invEnergy_radialMass {a : ℝ} (D : AngularEnergySection A k a δ) :
    angularRadialMass (fun r => D.χ r*angularWeight a δ r/r)
      (D.J.compLp (angularTail k D.u)) = ENNReal.ofReal D.invEnergy := by
  have hi := (localizedTail_hardy k D.u D.J _ D.weighted_mem D.dx_mem D.dx_weak).1
  change Integrable (fun x : Phys => ‖D.weighted x‖^2/‖x‖^2) μ at hi
  rw [invEnergy,ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _))]
  apply lintegral_congr
  intro x
  apply congrArg ENNReal.ofReal
  simp only [weighted,localizedTail,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,div_pow,sq_abs]
  ring

omit [TopologicalSpace.SeparableSpace H] in
/-- The zero-weight padded mass is exactly the one in the unweighted physical
section. It is determined before passing to the inverse-radius weighted base. -/
theorem unweighted_mass_radialMass (D : AngularEnergySection A 0 0 δ) :
    angularRadialMass D.χ (D.J.compLp (angularTail 0 D.u))=ENNReal.ofReal D.mass := by
  have integ := (memLp_two_iff_integrable_sq_norm D.weighted_mem.aestronglyMeasurable).mp D.weighted_mem
  change Integrable (fun x : Phys => ‖D.weighted x‖^2) μ at integ
  rw [mass,ofReal_integral_eq_lintegral_ofReal integ (.of_forall fun _ => sq_nonneg _)]
  apply lintegral_congr
  intro x
  apply congrArg ENNReal.ofReal
  simp only [weighted,localizedTail,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  simp [angularWeight]

end AngularEnergySection
end ThermalCrystals.Ground.ColumnEngine
