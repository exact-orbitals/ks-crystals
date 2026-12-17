import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Gain

/-! # One X derivative from the signed weak equation

A gate acts on both the transverse form space and its ambient Hilbert space.
The equation tests the original state against the gate applied twice. The
ordinary source needs no derivative. Only the flux and the error term in
the localization estimate contribute first derivatives to the bound.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped InnerProductSpace

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The loss in the localization estimate is measured on ambient values. -/
structure Gate (I : F →L[ℝ] H) where
  form : F →L[ℝ] F
  observe : H →L[ℝ] H
  loss : H →L[ℝ] H
  commute : I.comp form = observe.comp I
  symmetric : observe.toLinearMap.IsSymmetric
  localization : ∀ v, ‖form v‖^2 ≤ inner ℝ v (form (form v)) + ‖loss (I v)‖^2

variable {I : F →L[ℝ] H}

/-- One localized equation, for example the row for a fixed pair of Y letters.
The state has only one weak derivative in X. -/
structure Row (P : Gate I) (n : ℕ) where
  state : energyGraph n I
  source : Column n H
  flux : Column n F
  dFlux : Fin n → Column n F
  flux_gradient : HasHilbertWeakGradientN flux (fun i => dFlux i)
  equation : M1ReceiverEquation I P.form P.observe P.commute state source flux

namespace Row

variable {P : Gate I} (r : Row P n)

end Row
end ThermalCrystals.Ground.ColdGain
