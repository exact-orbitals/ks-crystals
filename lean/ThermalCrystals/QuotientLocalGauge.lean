module

public import ThermalCrystals.Uniqueness.FourierModesCartesian
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! The integral of a periodic function over a translated unit cell in `ℝ³` is the cell volume
times its integral over the torus. -/

open MeasureTheory Filter Set Topology Complex Function
open scoped ENNReal ContDiff ComplexConjugate
@[expose] public noncomputable section
local instance quotientGaugeCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
namespace ThermalCrystals.Quotient

/-- The unit cell of the lattice in `ℝ³` whose corner has reduced coordinates `a`. -/
def chartWindow (L : Lattice) (a : Fin 3 → ℝ) : Set Phys :=
  {x | ∀ i, toCoord L x i ∈ Ioc (a i) (a i + 1)}

/-- The integral of a periodic function over a unit cell of the lattice, for every position of the
cell. -/
theorem integral_lift_window (L : Lattice) (a : Fin 3 → ℝ) (F : Cell → ℂ) :
    (∫ x in chartWindow L a, L.lift F x) = (L.vol : ℂ) * ∫ θ, F θ ∂μcell := by
  have hvol : (volume : Measure Phys) = ENNReal.ofReal L.vol •
      Measure.map (coordMeasurableEquiv L) (volume : Measure (Fin 3 → ℝ)) := by
    change _ = ENNReal.ofReal |L.A.det| • Measure.map (fromCoord L) _
    rw [map_fromCoord_volume, smul_smul, ← ENNReal.ofReal_mul (abs_nonneg _),
      mul_inv_cancel₀ (abs_ne_zero.mpr L.det_ne_zero), ENNReal.ofReal_one, one_smul]
  rw [hvol, Measure.restrict_smul, integral_smul_measure, setIntegral_map_equiv,
    ENNReal.toReal_ofReal (show 0 ≤ L.vol from abs_nonneg L.A.det), Complex.real_smul, show μcell = (volume : Measure Cell) from rfl,
    UnitAddTorus.integral_preimage F a]
  congr 1
  have hpre : coordMeasurableEquiv L ⁻¹' chartWindow L a =
      {y : Fin 3 → ℝ | ∀ i, y i ∈ Ioc (a i) (a i + 1)} := by
    ext y
    change (∀ i, toCoord L (fromCoord L y) i ∈ _) ↔ _
    rw [toCoord_fromCoord]
    rfl
  rw [hpre]
  congr 1
  funext y
  change F (fun i => ((toCoord L (fromCoord L y) i : ℝ) : UnitAddCircle)) = _
  rw [toCoord_fromCoord]

end ThermalCrystals.Quotient
