module

public import ThermalCrystals.Ground.AxisBootstrapWeakPoisson
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Algebra.Star.Unitary
public import ThermalCrystals.Ground.PolarTestFunctions

/-! # The solid harmonics in Cartesian derivatives

A solid harmonic `Y` of degree `d` satisfies `ΔY = 0` and Euler's identity `x · ∇Y = d Y`.
-/

@[expose] public noncomputable section
open Set Metric Filter MeasureTheory MvPolynomial
open scoped InnerProductSpace Topology ContDiff

namespace ThermalCrystals.Ground.AxisBootstrap

variable {d : ℕ}

/-- `ΔY = 0` for the solid harmonic, in coordinates. -/
theorem sum_fderiv2_sphHarm (a : Fin (2*d+1)) (x : Phys) :
    ∑ i : Fin 3, fderiv ℝ (fun w => fderiv ℝ (sphHarm d a) w (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single i 1) = 0 := by
  have h (i : Fin 3) : (fun w => fderiv ℝ (sphHarm d a) w (EuclideanSpace.single i 1)) =
      peval (pderiv i (sphHarmPoly d a)) := funext fun w => fderiv_peval_single _ w i
  simp only [h, fderiv_peval_single]
  have hδ := congrArg (fun q => peval q x) (polyLap_sphHarmPoly d a)
  simpa only [polyLap_apply, peval_sum, peval_zero] using hδ

/-- Euler's identity for the solid harmonic, in derivative form. -/
theorem sum_coord_fderiv_sphHarm (a : Fin (2*d+1)) (x : Phys) :
    ∑ i : Fin 3, x i * fderiv ℝ (sphHarm d a) x (EuclideanSpace.single i 1) =
      d * sphHarm d a x := by
  change ∑ i : Fin 3, x i * fderiv ℝ (peval (sphHarmPoly d a)) x (EuclideanSpace.single i 1) =
    d * peval (sphHarmPoly d a) x
  simp only [fderiv_peval_single]
  exact peval_euler (isHomogeneous_sphHarmPoly d a) x

end ThermalCrystals.Ground.AxisBootstrap
