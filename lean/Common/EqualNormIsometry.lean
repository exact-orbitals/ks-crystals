import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Isometries between vectors of equal norm

Two vectors of equal norm in a real inner product space are related by a linear isometry
equivalence: the identity when they are equal, otherwise the reflection `I - 2P`, where `P` is
the orthogonal projection onto the span of their difference. In a finite-dimensional space such
an isometry preserves the volume, so integrals are invariant under composition with it.

This file holds only neutral Mathlib-level facts, so crystal files can use them without
importing molecular files.
-/

open MeasureTheory

namespace RealAnalysis.EqualNormIsometry

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Two vectors of equal norm are related by a linear isometry equivalence, namely the
reflection in the orthogonal complement of the span of their difference. -/
theorem exists_linearIsometryEquiv_of_norm_eq {x y : F} (hxy : ‖x‖ = ‖y‖) :
    ∃ U : F ≃ₗᵢ[ℝ] F, U x = y :=
  ⟨Submodule.reflection (ℝ ∙ (x - y))ᗮ, Submodule.reflection_sub hxy⟩

/-- Change of variables by a linear isometry equivalence in a real Bochner integral over a
finite-dimensional real inner product space with its Haar volume. -/
theorem integral_comp_linearIsometryEquiv [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (U : F ≃ₗᵢ[ℝ] F) (f : F → ℝ) :
    (∫ x, f (U x)) = ∫ x, f x :=
  U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding f

end RealAnalysis.EqualNormIsometry
