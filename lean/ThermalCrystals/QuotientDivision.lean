import ThermalCrystals.QuotientInverseGradient
import ThermalCrystals.QuotientCovProducts

/-! # The weak quotient rule for a bounded orbital in a Bloch fibre -/

open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.Quotient

/-- The physical weak derivative of the reciprocal of a real positive H¹ cell field.
Only an essential lower bound is required. -/
theorem covGrad_inv_of_floor (L : Lattice) {g : Cell → ℝ}
    (hg : MemH1 (fun x => (g x : ℂ))) {m : ℝ} (hm : 0 < m) (hfloor : ∀ᵐ x ∂μcell, m ≤ g x)
    (i : Fin 3) :
    (covGrad L 0 (memH1_inv_of_floor hg hm hfloor) i : Cell → ℂ) =ᵐ[μcell]
      fun x => -(covGrad L 0 hg i x) / (g x : ℂ)^2 := by
  exact inverse_gradient_of_coeff L hg hm hfloor i (covGrad L 0 hg i)
    (covGrad L 0 (memH1_inv_of_floor hg hm hfloor) i) (coeff_covGrad L 0 hg i)
    (coeff_covGrad L 0 (memH1_inv_of_floor hg hm hfloor) i)

/-- A bounded H¹ orbital divided by a positive H¹ field remains H¹. -/
theorem memH1_div_of_floor {f : Cell → ℂ} {g : Cell → ℝ}
    (hf : MemH1 f) (hfB : MemLp f ∞ μcell) (hg : MemH1 (fun x => (g x : ℂ)))
    {m : ℝ} (hm : 0 < m) (hfloor : ∀ᵐ x ∂μcell, m ≤ g x) :
    MemH1 (fun x => f x / (g x : ℂ)) := by
  simpa only [div_eq_mul_inv] using memH1_mul hf (memH1_inv_of_floor hg hm hfloor) hfB
    (memLp_top_inv_of_floor hg hm hfloor)

/-- Quotient rule in a general Bloch fibre; the denominator carries zero momentum. -/
theorem covGrad_div_of_floor (L : Lattice) (κ : Fin 3 → ℝ) {f : Cell → ℂ} {g : Cell → ℝ}
    (hf : MemH1 f) (hfB : MemLp f ∞ μcell) (hg : MemH1 (fun x => (g x : ℂ)))
    {m : ℝ} (hm : 0 < m) (hfloor : ∀ᵐ x ∂μcell, m ≤ g x) (i : Fin 3) :
    (covGrad L κ (memH1_div_of_floor hf hfB hg hm hfloor) i : Cell → ℂ) =ᵐ[μcell]
      fun x => covGrad L κ hf i x / (g x : ℂ) -
        f x * covGrad L 0 hg i x / (g x : ℂ)^2 := by
  have h := covGrad_mul_add L κ 0 hf (memH1_inv_of_floor hg hm hfloor) hfB
    (memLp_top_inv_of_floor hg hm hfloor) i
  simp only [add_zero] at h
  filter_upwards [h, covGrad_inv_of_floor L hg hm hfloor i] with x hx hi
  simp only [div_eq_mul_inv]
  rw [hx, hi]
  ring

end ThermalCrystals.Quotient
