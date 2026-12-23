module

public import Mathlib

/-! # The coefficients of the explicit solution of the equation with two Coulomb poles -/

@[expose] public noncomputable section
namespace ThermalCrystals.Ground.FactorizedCorner

/-- The coefficient `1 / n` of the term of degree two. -/
def degreeTwoCoeff (n : ℕ) : ℝ := (n:ℝ)⁻¹

/-- The coefficient of the term of degree four. -/
def degreeFourCoeff (n : ℕ) : ℝ := degreeTwoCoeff n/(2*(n+2))

/-- The coefficient of the term of degree five. -/
def degreeFiveCoeff (n : ℕ) (Z κ : ℝ) : ℝ := -2*(degreeTwoCoeff n*κ+Z*degreeFourCoeff n)/(5*(n+3))

/-- The radial function `degreeFourCoeff n r⁴ + degreeFiveCoeff n r⁵` in the first variable. -/
def solutionFactor (n : ℕ) (Z κ r : ℝ) : ℝ := degreeFourCoeff n*r^4 + degreeFiveCoeff n Z κ*r^5

/-- The radial part of the operator in the first variable, applied to the terms of degree four and
five, cancels the terms of degree two and three. A term of degree four remains. -/
theorem radial_coefficients (n : ℕ) (Z κ r : ℝ) (hr : r ≠ 0) :
    -(4*(n+2:ℝ)*degreeFourCoeff n*r^2 + 5*(n+3:ℝ)*degreeFiveCoeff n Z κ*r^3)/2 -
      (Z/r)*solutionFactor n Z κ r =
      -degreeTwoCoeff n*r^2 + degreeTwoCoeff n*κ*r^3 - Z*degreeFiveCoeff n Z κ*r^4 := by
  have h2 : (n:ℝ)+2 ≠ 0 := by positivity
  have h3 : (n:ℝ)+3 ≠ 0 := by positivity
  unfold solutionFactor degreeFiveCoeff degreeFourCoeff
  field_simp [h2,h3,hr]
  ring

end ThermalCrystals.Ground.FactorizedCorner
