module

public import ThermalCrystals.Ground.SobolevTraceFourier

/-! # Jets do not depend on the real inner product

A jet stated for the real restriction of a complex inner product is a jet for any real
inner product with the same scalar tower, since both give the same real normed space. -/

@[expose] public section

namespace ThermalCrystals.Ground

/-- A jet for the real part of the complex inner product is a jet for the given real inner
product. -/
theorem IsHilbertSobolevJet.of_real {m : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [InnerProductSpace ℝ H] [IsScalarTower ℝ ℂ H] {p : ℕ}
    {J : List (Fin m) → EuclideanSpace ℝ (Fin m) → H}
    (hJ : @IsHilbertSobolevJet m H _ InnerProductSpace.complexToReal p J) :
    IsHilbertSobolevJet p J :=
  IsHilbertSobolevJet.mk
    (@IsHilbertSobolevJet.memLp m H _ InnerProductSpace.complexToReal p J hJ) (fun w hw =>
    Eq.mpr (congrArg (fun N : NormedSpace ℝ H =>
        @HasHilbertWeakGradientN m H _ N (J w) (fun j => J (j :: w)))
      (normedSpace_eq_complexToReal (H := H)))
      (@IsHilbertSobolevJet.weak m H _ InnerProductSpace.complexToReal p J hJ w hw))

end ThermalCrystals.Ground
