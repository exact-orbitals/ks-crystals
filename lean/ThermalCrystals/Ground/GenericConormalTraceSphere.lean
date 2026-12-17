import ThermalCrystals.Ground.GenericConormalTraceSum
import ThermalCrystals.Ground.GenericConormalTracePolar
import ThermalCrystals.Ground.GenericConormalWeak

/-! # Trace of the actual physical column on a three-dimensional shell -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal
namespace ThermalCrystals.Ground.ColumnEngine

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

omit [TopologicalSpace.SeparableSpace H] [CompleteSpace H] in
theorem ConormalGenerator.dilation_eq_radial (g : Fin 3 → Phys → H) (x : Phys) :
    dilation.ofGradient g x = ‖x‖ • radialGradientField g x := by
  by_cases hx : x = 0
  · subst x; simp [ofGradient]
  have h (i : Fin 3) : ‖x‖*(x i/‖x‖) = x i := by field_simp
  simp only [ofGradient,coeff,radialGradientField,Finset.smul_sum,smul_smul,h]
  rfl

end ThermalCrystals.Ground.ColumnEngine
