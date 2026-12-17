import ThermalCrystals.OperatorLayerCompactness

/-!
# Trace norm on a common kinetic sublevel

The compression is in one fixed Fourier basis for both spectral records.
Its finite matrix entries depend continuously on the represented operator.
The existing uniform Fourier tail then supplies a modulus independent of
the choice of eigenvectors, their enumeration and the two records.
-/
open MeasureTheory Filter Set Topology Complex InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace
noncomputable section

namespace ThermalCrystals.Passage
open DensityMatrix OperatorLayerCompression OperatorLayerCompactness OperatorLayerProbes
local notation "H" => Lp ℂ 2 μcell
local notation "BOp" => H →L[ℂ] H
local instance : NormedAddCommGroup BOp := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℂ BOp := ContinuousLinearMap.toNormedSpace

private def finiteBlock (δ : DensityMatrix) (N : ℕ) : BOp →L[ℂ] StrongDual ℂ BOp :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
    (mixedFunctional (δ.vector j) (δ.vector i)).smulRight (mixedFunctional (δ.vector i) (δ.vector j))

private theorem finiteBlock_operator (γ δ : DensityMatrix) (N : ℕ) :
    finiteBlock δ N γ.operator = γ.compressedFunctional (δ.spectralProjection N) := by
  rw [compressedFunctional_expansion]
  simp only [finiteBlock, sum_apply, ContinuousLinearMap.smulRight_apply, traceFunctional_rankOne]
  rfl

/-- Uniform continuity of the inverse passage from operator norm to trace norm on
a kinetic sublevel. The common cutoff and its operator-norm tolerance depend
only on the fixed reference fibre, the kinetic cap and the requested accuracy. -/
theorem traceDistance_lt_of_operator_sub_lt (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ)
    (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ γ η : DensityMatrix, ∀ hγ : γ.FiniteKinetic L κ, ∀ hη : η.FiniteKinetic L κ,
      γ.kineticEnergy L κ hγ ≤ K → η.kineticEnergy L κ hη ≤ K →
      ‖γ.operator - η.operator‖ < d → γ.traceDistance η < ε := by
  obtain ⟨N,hN⟩ := uniform_fourier_compression L hκ K (show 0 < ε / 3 by positivity)
  let δ := oneMode L κ 0
  obtain ⟨d,hd,hblock⟩ := (Metric.continuousAt_iff.mp
    ((finiteBlock δ N).continuous.continuousAt (x := 0))) (ε / 3) (by positivity)
  refine ⟨d,hd,fun γ η hγ hη hKγ hKη hsmall ↦ ?_⟩
  have hc := hblock (show dist (γ.operator - η.operator) 0 < d by simpa using hsmall)
  rw [map_zero, dist_zero_right, map_sub, finiteBlock_operator, finiteBlock_operator] at hc
  let P := δ.spectralProjection N
  have hfirst := hN γ hγ hKγ
  have hlast := hN η hη hKη
  change ‖γ.traceFunctional - γ.compressedFunctional P‖ < ε / 3 at hfirst
  change ‖η.traceFunctional - η.compressedFunctional P‖ < ε / 3 at hlast
  change ‖γ.compressedFunctional P - η.compressedFunctional P‖ < ε / 3 at hc
  rw [norm_sub_rev] at hlast
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (γ.traceFunctional) (γ.compressedFunctional P) (η.compressedFunctional P)
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (γ.traceFunctional) (η.compressedFunctional P) (η.traceFunctional)
  unfold traceDistance
  linarith

end ThermalCrystals.Passage
