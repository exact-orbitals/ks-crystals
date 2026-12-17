import ThermalCrystals.Ground.GenericAngularEnergy
import ThermalCrystals.Ground.GenericProductEnergyEquation

/-! # The weak test and the generic weighted angular estimate with source -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace ThermalCrystals.Ground.ColumnEngine

variable {H Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q] {ny k : ℕ} {A : AngularEnergyFibre H Q ny} {a δ : ℝ}

/-- Data of the weak equation and its IMS expansions at one fixed regularization.
The source can be a distribution on the energy test space `V`. Its argument has physical
representative `g* g E_k u`, and every lower section belongs to the actual lower-degree mode. -/
structure AngularWeakTest (D : AngularEnergySection A k a δ) (ε Z ζ shift L : ℝ) where
  V : Type*
  [groupV : NormedAddCommGroup V]
  [normedV : NormedSpace ℂ V]
  toColumn : V →L[ℂ] Lp H 2 (volume : Measure Phys)
  (formAction source : V →L⋆[ℂ] ℂ)
  equation : ProductEnergyEquation.{_, 0, 0} V formAction source
  test : V
  test_mem : test ∈ equation.energyCore
  test_coe : ∀ᵐ x ∂(volume : Measure Phys), toColumn test x =
    (angularWeight a δ ‖x‖*D.χ ‖x‖)^2 • D.J.adjoint (D.J (angularTail k D.u x))
  lower : Fin k → Phys → Q
  lower_coe : ∀ d, ∀ᵐ x ∂(volume : Measure Phys), A.embed (lower d x) =
    D.χ ‖x‖ • D.J (angularProj (d:ℕ) D.u x)
  lower_int : ∀ d : Fin k, Integrable (fun x : Phys => (angularWeight (angularExponent (d:ℕ) ε) δ ‖x‖)^2*‖lower d x‖^2) volume
  /-- Terms in the tested kinetic, form, off-diagonal, pole and drift pairings. -/
  (xPair yPair formPair offDiag pole drift : ℝ)
  /-- Squared norms of the derivatives of the full test multiplier. -/
  (xIMS yIMS spectatorIMS : ℝ≥0)
  /-- Squared chart-cutoff contributions after splitting off the radial weight derivative. -/
  (cutoffX cutoffY : ℝ≥0)
  expanded : xPair+yPair+formPair+offDiag + drift-pole = (formAction test).re
  x_identity : xPair = D.xEnergy/2-xIMS/2
  y_identity : yPair = D.yEnergy/2-yIMS/2
  form_ims : D.formEnergy-spectatorIMS/2-shift*D.mass ≤ formPair
  radial_cost : (xIMS:ℝ) ≤ a*((k:ℝ)+1/2)*D.invEnergy+2*cutoffX
  transverse_cost : (yIMS:ℝ) ≤ cutoffY
  pole_le : pole ≤ Z*Real.sqrt D.invEnergy*Real.sqrt D.mass
  /-- The y drift differentiates the bare column. Replacing it by the derivative
  of the localized column incurs the y-mask derivative and a scalar mass. -/
  drift_le : -drift ≤ ζ*Real.sqrt D.yEnergy*Real.sqrt D.mass + (cutoffY:ℝ)/2 + ζ^2/2*D.mass
  off_le : -offDiag ≤ L*Real.sqrt D.formEnergy*Real.sqrt
    (∑ d : Fin k, ∫ x : Phys, (angularWeight (angularExponent (d:ℕ) ε) δ ‖x‖)^2*‖lower d x‖^2)

namespace AngularWeakTest
attribute [local instance] groupV normedV
variable {D : AngularEnergySection A k a δ} {ε Z ζ shift L : ℝ}

end AngularWeakTest
end ThermalCrystals.Ground.ColumnEngine
