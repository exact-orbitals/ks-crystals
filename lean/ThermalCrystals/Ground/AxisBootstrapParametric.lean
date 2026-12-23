module

public import ThermalCrystals.Ground.AxisBootstrapLaplacian
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Differentiating compact parameter averages in the physical chart coordinates -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.AxisBootstrap

/-- The directional derivative with respect to the chart coordinates at a fixed scalar parameter. -/
private def parameterD {d : ℕ} (F : Chart d × ℝ → ℝ) (v : Chart d) (p : Chart d × ℝ) :=
  fderiv ℝ F p (v,0)

private theorem parameterD_smooth {d : ℕ} {F : Chart d × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (v : Chart d) : ContDiff ℝ ∞ (parameterD F v) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem slice_derivative {d : ℕ} {F : Chart d × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (z : Chart d) (t : ℝ) : fderiv ℝ (fun y => F (y,t)) z =
      (fderiv ℝ F (z,t)).comp (ContinuousLinearMap.inl ℝ (Chart d) ℝ) :=
  (((hF.differentiable (by simp)).differentiableAt.hasFDerivAt).comp z
    (hasFDerivAt_prodMk_left z t)).fderiv

private theorem slice_apply {d : ℕ} {F : Chart d × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (z v : Chart d) (t : ℝ) : fderiv ℝ (fun y => F (y,t)) z v = parameterD F v (z,t) := by
  rw [slice_derivative hF]
  rfl

private theorem average_deriv {d : ℕ} {F : Chart d × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (K : Set ℝ) (hK : IsCompact K) (z v : Chart d) :
    fderiv ℝ (fun y => ∫ t in K, F (y,t)) z v = ∫ t in K, parameterD F v (z,t) := by
  have h := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (μ := volume)
    (f := fun y t => F (y,t)) (x₀ := z) (u := univ) univ_mem hK
    hK.measure_lt_top.ne (Subset.rfl : K⊆K) (hF.of_le (by simp)).contDiffOn
  have hc : Continuous (fun t => fderiv ℝ (fun y => F (y,t)) z) := by
    simp only [slice_derivative hF]
    exact ((hF.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  rw [h.fderiv,ContinuousLinearMap.integral_apply (hc.continuousOn.integrableOn_compact hK)]
  simp only [slice_apply hF]

/-- Cartesian Laplacian commutes with a compact parameter average of smooth tests. -/
theorem laplacian_setIntegral {d : ℕ} {F : Chart d × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (K : Set ℝ) (hK : IsCompact K) (z : Chart d) :
    laplacian (fun y => ∫ t in K, F (y,t)) z = ∫ t in K, laplacian (fun y => F (y,t)) z := by
  simp only [laplacian,average_deriv hF K hK,
    average_deriv (parameterD_smooth hF _) K hK,slice_apply hF,
    slice_apply (parameterD_smooth hF _)]
  rw [integral_finsetSum]
  intro i hi
  exact ((parameterD_smooth (parameterD_smooth hF _) _).continuous.comp
    (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hK

end ThermalCrystals.Ground.AxisBootstrap
