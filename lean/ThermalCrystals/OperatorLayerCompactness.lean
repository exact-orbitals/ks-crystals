import ThermalCrystals.OperatorLayerFourierTail
import ThermalCrystals.OperatorLayerMass
import ThermalCrystals.OperatorLayerTraceClass
import Mathlib.Analysis.Normed.Module.FiniteDimension

open MeasureTheory Filter Set Topology Complex InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals.OperatorLayerCompactness
open DensityMatrix OperatorLayerProbes OperatorLayerCompression OperatorLayerFourierTail OperatorLayerMass OperatorLayerTraceClass
local notation "H" => Lp ℂ 2 μcell
local notation "BOp" => H →L[ℂ] H
local notation "D" => StrongDual ℂ BOp
local instance compactnessOperatorNormedGroup : NormedAddCommGroup BOp := ContinuousLinearMap.toNormedAddCommGroup
local instance compactnessOperatorNormedSpace : NormedSpace ℂ BOp := ContinuousLinearMap.toNormedSpace

/-- Bounded finite compressions lie in a bounded ball of an explicit finite-dimensional
space of mixed vector functionals, hence form a totally bounded set in trace norm. -/
theorem compressed_totallyBounded (δ : DensityMatrix) (N : ℕ) (M : ℝ) :
    TotallyBounded {F : D | ∃ γ : DensityMatrix, γ.trace ≤ M ∧
      F = γ.compressedFunctional (δ.spectralProjection N)} := by
  classical
  let v : Fin N × Fin N → D := fun p => mixedFunctional (δ.vector p.1) (δ.vector p.2)
  let S : Submodule ℂ D := Submodule.span ℂ (Set.range v)
  let : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  have hmem (γ : DensityMatrix) : γ.compressedFunctional (δ.spectralProjection N) ∈ S := by
    rw [compressedFunctional_expansion]
    apply S.sum_mem
    intro i hi
    apply S.sum_mem
    intro j hj
    apply S.smul_mem
    exact Submodule.subset_span ⟨(⟨i, Finset.mem_range.mp hi⟩, ⟨j, Finset.mem_range.mp hj⟩), rfl⟩
  have hK : IsCompact ((fun x : S => (x : D)) '' Metric.closedBall (0 : S) M) :=
    (isCompact_closedBall (0 : S) M).image continuous_subtype_val
  apply hK.totallyBounded.subset
  intro F hF
  obtain ⟨γ, hγ, rfl⟩ := hF
  refine ⟨⟨γ.compressedFunctional (δ.spectralProjection N), hmem γ⟩, ?_, rfl⟩
  change dist (γ.compressedFunctional (δ.spectralProjection N) : D) 0 ≤ M
  rw [dist_zero_right]
  exact (compression_norm_le γ δ N).trans hγ

/-- Trace-norm approximation by a fixed finite Fourier compression is uniform on a
kinetic sublevel. The rank cutoff is shared by all spectral presentations in that set. -/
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

/-- Kinetic sublevels are relatively compact in the actual variational trace norm.
The compact closure lies in the trace-class normal-pairing space below. -/
theorem kinetic_sublevel_totallyBounded (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ)
    (K : ℝ) : TotallyBounded {F : D | ∃ γ : DensityMatrix,
      ∃ hT : γ.FiniteKinetic L κ, γ.kineticEnergy L κ hT ≤ K ∧ F = γ.traceFunctional} := by
  classical
  obtain ⟨A, _, htrace⟩ := trace_le_kinetic L
  apply Metric.totallyBounded_iff.2
  intro ε hε
  obtain ⟨N, hN⟩ := uniform_fourier_compression L hκ K (show 0 < ε / 2 by positivity)
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.1
    (compressed_totallyBounded (oneMode L κ 0) N (A + K)) (ε / 2) (by positivity)
  refine ⟨t, ht, ?_⟩
  intro F hF
  obtain ⟨γ, hT, hTK, rfl⟩ := hF
  have htraceγ : γ.trace ≤ A + K := (htrace κ hκ γ hT).trans (add_le_add le_rfl hTK)
  have hcomp := hcover ⟨γ, htraceγ, rfl⟩
  simp only [Set.mem_iUnion, Metric.mem_ball] at hcomp ⊢
  obtain ⟨G, hGt, hG⟩ := hcomp
  refine ⟨G, hGt, ?_⟩
  have hdist : dist γ.traceFunctional (γ.compressedFunctional ((oneMode L κ 0).spectralProjection N)) < ε / 2 := by
    rw [dist_eq_norm]
    exact hN γ hT hTK
  exact (dist_triangle _ _ _).trans_lt (by linarith)

/-- The closure is compact in the ambient dual's trace norm. This is relative
compactness, without asserting closedness of the admissible spectral-record image. -/
theorem kinetic_sublevel_compact_closure (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ)
    (K : ℝ) : IsCompact (closure {F : D | ∃ γ : DensityMatrix,
      ∃ hT : γ.FiniteKinetic L κ, γ.kineticEnergy L κ hT ≤ K ∧ F = γ.traceFunctional}) :=
  (kinetic_sublevel_totallyBounded L hκ K).closure.isCompact_of_isClosed isClosed_closure

end ThermalCrystals.OperatorLayerCompactness
