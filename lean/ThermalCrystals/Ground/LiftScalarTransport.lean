import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Read a complex Hilbert observation in the real receiver

The real inner product is the one induced by this complex space. The
choice is local to these laws. Restriction preserves the underlying action.
-/

noncomputable section
open scoped InnerProductSpace

namespace ThermalCrystals.Ground.LiftRegularity.ScalarTransport

attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Complex testing places the test in the first slot. The real pairing
places the measured vector first. -/
theorem read (test value : H) :
    inner ℝ value test = (inner ℂ test value).re := by
  rw [real_inner_comm]
  exact real_inner_eq_re_inner ℂ test value

/-- Restrict a symmetric action on the same vectors, without a second
real symmetry hypothesis or a change of norm. -/
theorem symmetric {A : H →L[ℂ] H} (h : A.toLinearMap.IsSymmetric) :
    (A.restrictScalars ℝ).toLinearMap.IsSymmetric :=
  fun u v => congrArg Complex.re (h u v)

end ThermalCrystals.Ground.LiftRegularity.ScalarTransport
