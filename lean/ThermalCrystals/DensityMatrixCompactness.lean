module

public import ThermalCrystals.DensityMatrixFourierTail
public import ThermalCrystals.DensityMatrixMass
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Density matrices of bounded kinetic energy are approximated in trace norm, uniformly, by their
compressions to finitely many plane waves. -/

open MeasureTheory Filter Set Topology Complex InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace
@[expose] public noncomputable section
namespace ThermalCrystals.OperatorLayerCompactness
open DensityMatrix OneModeDensityMatrix OperatorLayerCompression OperatorLayerFourierTail OperatorLayerMass
local notation "H" => Lp ℂ 2 μcell
local notation "BOp" => H →L[ℂ] H
local instance compactnessOperatorNormedGroup : NormedAddCommGroup BOp := ContinuousLinearMap.toNormedAddCommGroup
local instance compactnessOperatorNormedSpace : NormedSpace ℂ BOp := ContinuousLinearMap.toNormedSpace

/-- The compression to finitely many plane waves approximates every density matrix of kinetic
energy at most `K` in trace norm, with one number of plane waves for all of them. -/
theorem uniform_fourier_compression (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ)
    (K : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ,
    ∀ γ : DensityMatrix, ∀ hT : γ.FiniteKinetic L κ,
      γ.kineticEnergy L κ hT ≤ K →
      ‖γ.traceFunctional - γ.compressedFunctional ((oneMode L κ 0).spectralProjection N)‖ < ε := by
  obtain ⟨A, hA, htrace⟩ := trace_le_kinetic L
  let M := A + K
  let r := ε / (2 * (|M| + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hrM : r * M < ε / 2 := by
    have hh : M < |M| + 1 := by linarith [le_abs_self M]
    have hm := mul_lt_mul_of_pos_left hh hr
    have he : r * (|M| + 1) = ε / 2 := by dsimp [r]; field_simp
    linarith
  obtain ⟨N, hN⟩ := uniform_fourier_defectMass L hκ K (show 0 < r * ε / 2 by positivity)
  refine ⟨N, ?_⟩
  intro γ hT hTK
  have ht : γ.trace ≤ M := (htrace κ hκ γ hT).trans (add_le_add le_rfl hTK)
  have hb := compression_difference_le γ (oneMode L κ 0) N hr
  have hd := mul_lt_mul_of_pos_left (hN γ hT hTK) (inv_pos.mpr hr)
  have he : r⁻¹ * (r * ε / 2) = ε / 2 := by field_simp
  rw [he] at hd
  have hh := mul_le_mul_of_nonneg_left ht hr.le
  linarith

end ThermalCrystals.OperatorLayerCompactness
