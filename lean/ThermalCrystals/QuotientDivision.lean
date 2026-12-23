module

public import ThermalCrystals.QuotientInverseGradient
public import ThermalCrystals.QuotientCovProducts

/-! # The derivative of the reciprocal of a positive function -/

open MeasureTheory Filter
open scoped ENNReal
@[expose] public noncomputable section
namespace ThermalCrystals.Quotient

/-- If a real H¹ function `g` has a positive lower bound, then the derivative of `1/g` is
`-(∂g)/g²`. -/
theorem covGrad_inv_of_floor (L : Lattice) {g : Cell → ℝ}
    (hg : MemH1 (fun x => (g x : ℂ))) {m : ℝ} (hm : 0 < m) (hfloor : ∀ᵐ x ∂μcell, m ≤ g x)
    (i : Fin 3) :
    (covGrad L 0 (memH1_inv_of_floor hg hm hfloor) i : Cell → ℂ) =ᵐ[μcell]
      fun x => -(covGrad L 0 hg i x) / (g x : ℂ)^2 := by
  exact inverse_gradient_of_coeff L hg hm hfloor i (covGrad L 0 hg i)
    (covGrad L 0 (memH1_inv_of_floor hg hm hfloor) i) (coeff_covGrad L 0 hg i)
    (coeff_covGrad L 0 (memH1_inv_of_floor hg hm hfloor) i)

end ThermalCrystals.Quotient
