import ThermalCrystals.Ground.GenericAngularPolynomial

/-! # Coefficient of a homogeneous source multiplier applied to a degree projection -/

noncomputable section

open MeasureTheory Metric MvPolynomial

universe u v

namespace ThermalCrystals.Ground

/-- The normalized coupling of one homogeneous monomial or polynomial with a degree-`d`
partial wave. The physical support and weight may be included in `A`. At `p+d=e.1` the
radius factor is exactly one, leaving the lower-mode coupling to feed ShellRates. -/
def liftedSource_polynomial_coupling_statement : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {p d : ℕ} (P : Poly3), P.IsHomogeneous p →
    ∀ (A : H →L[ℂ] K) (u : Phys → H) (e : SphIdx), e.1 ≤ p + d →
    ∀ {r : ℝ}, 0 < r →
      r⁻¹ ^ e.1 • angCoeff e (fun x => peval P x • A (partialWave d u x)) r =
        r ^ (p + d - e.1) •
          ∑ i : Fin (2 * d + 1),
            (∫ ω : sphere (0 : Phys) 1, Yk e ω * peval P ω * Yk ⟨d, i⟩ ω ∂sphMeasure) •
              A (r⁻¹ ^ d • angCoeff ⟨d, i⟩ u r)

end ThermalCrystals.Ground
