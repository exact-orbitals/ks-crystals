import ThermalCrystals.Uniqueness.ZoneDensity
import ThermalCrystals.WeakDensityFloor
import ThermalCrystals.ProbeFree

/-! Trace and mass of the continuum spin-summed diagonal. -/

open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.ContinuumTarget

/-- The integrated physical density has exactly the integrated FD trace.
This holds for every joint density realization of the same Bloch state. -/
theorem mass_eq_zone_trace {L : Lattice} {v r : Cell → ℝ} {β μ : ℝ}
    (B : BlochFDRep L β μ v r) :
    (∫ x, r x ∂cellMeasure L) = ∫ κ in BZ, ∑' i, fd β μ ((B.E κ).ε i) := by
  rw [cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal (vol_pos L).le, smul_eq_mul,
    ← integral_const_mul, integral_congr_ae B.density, ← integral_prod_symm _ B.integrable,
    integral_prod _ B.integrable]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_BZ, B.integrable.prod_right_ae] with κ hκ hi
  exact (Uniqueness.fibre_density_hasSum_mass (B.E κ) β μ (B.summable κ hκ) hi).tsum_eq.symm

/-- The trace is measurable and integrable even if the individual orbital
labels in a Bloch representation are not measurable. -/
theorem integrable_zone_trace {L : Lattice} {v d : Cell → ℝ} {β μ : ℝ}
    (B : BlochFDRep L β μ v d) :
    IntegrableOn (fun k => ∑' i, fd β μ ((B.E k).ε i)) BZ := by
  apply B.integrable.integral_prod_left.congr
  filter_upwards [ae_restrict_mem measurableSet_BZ,B.integrable.prod_right_ae] with k hk hi
  exact (Uniqueness.fibre_density_hasSum_mass (B.E k) β μ (B.summable k hk) hi).tsum_eq.symm

end ThermalCrystals.ContinuumTarget
