module

public import ThermalCrystals.Uniqueness.GibbsL2Forms
public import ThermalCrystals.Uniqueness.DensityComparison
public import ThermalCrystals.ReferenceMeasure

/-! The comparison of the densities of two potentials at a common chemical potential, for
potentials in `L²`. -/

open MeasureTheory Filter Set
open scoped ENNReal
@[expose] public noncomputable section
namespace ThermalCrystals.PrescribedDensity
open Uniqueness

/-- If `v` and `w` represent the bounded densities `r` and `d`, then `∫ (v - w)(r - d) ≤ 0`, with
equality only if `v = w`. -/
theorem integrated_density_comparison {L : Lattice} {β μ : ℝ} (hβ : 0 < β)
    {v w r d : Cell → ℝ} (hv : MemLp v 2 μcell) (hw : MemLp w 2 μcell)
    (hr : MemLp r ∞ μcell) (hd : MemLp d ∞ μcell)
    (B : BlochFDRep L β μ v r) (C : BlochFDRep L β μ w d) :
    (∫ x, (v x - w x) * (r x - d x) ∂cellMeasure L) ≤ 0 ∧
    ((∫ x, (v x - w x) * (r x - d x) ∂cellMeasure L) = 0 → v =ᵐ[μcell] w) := by
  have comparison := density_comparison hβ (.of_memLp_two hv) (.of_memLp_two hw) hr hd B C
  simp only [sub_sub_sub_cancel_right] at comparison
  have hvol := vol_pos L
  rw [cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal hvol.le, smul_eq_mul]
  exact ⟨mul_nonpos_of_nonneg_of_nonpos hvol.le comparison.1,
    fun h => (comparison.2 ((mul_eq_zero.mp h).resolve_left hvol.ne')).mono
      fun _ hx => sub_left_inj.mp hx⟩

end ThermalCrystals.PrescribedDensity
