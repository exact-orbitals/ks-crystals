import ThermalCrystals.Ground.PhysicalConormalLinearProfile
import ThermalCrystals.Ground.GenericAngularGradientProjection

/-! # Remove low harmonics before multiplying by a linear Taylor term

The identity holds for each fixed real operator on the ambient fibre.
Neither the shifted form nor a derivative is passed through the operator.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
open private ColumnEngine.coeff_tail from ThermalCrystals.Ground.GenericAngularGradientProjection
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "rad" => (volume.restrict (Ioi (0:ℝ)))

private theorem kept_modes (k d : ℕ) (hd : k ≤ d) (u : Column 3 H) :
    ∀ᵐ r ∂rad, ∀ a : Fin (2*d+1),
      normalizedModeAtRadius ⟨d,a⟩ (angularTail k u) r = normalizedModeAtRadius ⟨d,a⟩ u r := by
  apply ae_all_iff.mpr
  intro a
  filter_upwards [ColumnEngine.coeff_tail ⟨d,a⟩ k u] with r hr
  change (r⁻¹ ^ d) • angCoeff ⟨d,a⟩ (angularTail k u) r =
    (r⁻¹ ^ d) • angCoeff ⟨d,a⟩ u r
  rw [hr,if_neg (not_lt.mpr hd),one_smul]

end ThermalCrystals.Ground.LiftRegularity
