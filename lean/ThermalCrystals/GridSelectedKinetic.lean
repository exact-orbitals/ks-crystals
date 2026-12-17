import ThermalCrystals.ContinuumTargetTrial
import ThermalCrystals.GridMinimizer

/-! Quantitative kinetic control of the actual density-constrained minimizer.
All constants precede the target and the mesh. The comparison state has the
specified physical density multiplier t, so it can also test changes in mass. -/
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.GridMinimizer

/-- Exact total occupation of any feasible state in probability-cell normalization. -/
theorem grid_trace_eq_integral {L : Lattice} {ρ : Cell → ℝ} {G : ℕ} (hG : 0 < G)
    (γ : GridStates L G) (hd : HasGridDensity hG γ ρ) :
    gridWeight G hG * (∑ j, (γ j).matrix.trace) = L.vol * ∫ θ, ρ θ ∂μcell := by
  have he := integral_congr_ae hd
  rw [integral_const_mul, integral_const_mul,integral_finsetSum _
    (fun j _ => (γ j).matrix.density_integrable)] at he
  simpa only [DensityMatrix.integral_density] using he.symm

end ThermalCrystals.GridMinimizer
