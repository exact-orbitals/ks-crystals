import ThermalCrystals.GroundSmallPowerMoments
import ThermalCrystals.GroundSmallPowerPoincare

/-! The finite-lattice Fourier Poincaré estimate applied to real powers of the
same positive function gives a uniform product of the small signed moments. -/
open MeasureTheory
noncomputable section
namespace ThermalCrystals.BottomLower

theorem ground_small_power_product_of_kinetic (L : Lattice) (z : Cell → ℝ)
    (hz : AEStronglyMeasurable z μcell) {l u b K : ℝ} (hl : 0 < l)
    (hlu : ∀ᵐ x ∂μcell, l ≤ z x ∧ z x ≤ u) (hK : 0 ≤ K) (hb : 0 < b)
    (hbK : (groundPoincareConst L*K)*b^2 ≤ 1/2)
    (hT : ∀ s : ℝ, s ≠ 0 → |s| ≤ b →
      let w := fun x => ((z x ^ (s/2) : ℝ) : ℂ)
      MemH1 w ∧ (kinForm L 0 w w).re ≤ K*s^2*(∫ x, z x^s ∂μcell)) :
    (∫ x, z x^b ∂μcell)*(∫ x, z x^(-b) ∂μcell) ≤
      Real.exp (8*(groundPoincareConst L*K)*b^2) := by
  apply QuotientThermal.small_power_moment_product hz hl hlu
    (mul_nonneg (groundPoincareConst_pos L).le hK) hb hbK
  intro s hs
  by_cases hs0 : s = 0
  · simp [hs0]
  · obtain ⟨hw,ht⟩ := hT s hs0 hs
    exact ground_small_power_recurrence L z (hlu.mono fun _ hx => hl.le.trans hx.1) s K hw ht

end ThermalCrystals.BottomLower
