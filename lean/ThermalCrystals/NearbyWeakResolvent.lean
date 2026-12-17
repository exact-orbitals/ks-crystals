import ThermalCrystals.WeakQuotientEquation

/-! Variational equation for a finite-mesh weighted magnetic resolvent.
All pairings use the normalized Haar cell. -/
open MeasureTheory Complex
open scoped ENNReal ComplexConjugate
noncomputable section
namespace ThermalCrystals.Nearby
open ThermalCrystals.Quotient

/-- The weak equation of (I + h Aκ)⁻¹, tested against the full Fourier H¹.
Here Aκ is the differential ground transform of the shifted physical fibre. -/
def IsMagneticResolvent (L : Lattice) (κ : Fin 3 → ℝ) (g : Cell → ℝ)
    (h : ℝ) (f u : Cell → ℂ) : Prop :=
  ∃ hu : MemH1 u, ∀ η : Cell → ℂ, ∀ hη : MemH1 η,
    (h:ℂ)/2 * (∑ i, ∫ x, (g x:ℂ)^2 *
      (conj (covGrad L κ hu i x) * covGrad L κ hη i x) ∂μcell) +
      (∫ x, (g x:ℂ)^2 * (conj (u x) * η x) ∂μcell) =
      ∫ x, (g x:ℂ)^2 * (conj (f x) * η x) ∂μcell

end ThermalCrystals.Nearby
