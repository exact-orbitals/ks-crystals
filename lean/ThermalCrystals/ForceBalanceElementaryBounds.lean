module

public import ThermalCrystals.H2Cont
public import ThermalCrystals.GibbsForceModes
public import ThermalCrystals.QuotientProducts
public import ThermalCrystals.GibbsKineticHeatTrace
public import ThermalCrystals.ForceBalanceNuclearSubtraction

/-! # Three elementary bounds

The file contains the convergence of the lattice sum `∑ (1 + |n|²)⁻²`, a bound of the squared
kinetic energy by fourth powers of the momenta, and the bound of the mean of `4 V ρ`. -/

@[expose] public noncomputable section
open MeasureTheory Filter Topology Complex
open scoped ENNReal ComplexConjugate

namespace ThermalCrystals
open Real

end ThermalCrystals

namespace ThermalCrystals.Interacting

/-- The squared kinetic energy is at most the sum of the fourth powers of the components of the
momentum. -/
theorem kin_sq_le_quartic (S : Lattice) (n : Fin 3 → ℤ) :
    (S.kin 0 n)^2 ≤ ∑ j, (S.momentum 0 n j)^4 := by
  unfold Lattice.kin
  simp only [Fin.sum_univ_three]
  generalize S.momentum 0 n 0 = a
  generalize S.momentum 0 n 1 = b
  generalize S.momentum 0 n 2 = c
  nlinarith [sq_nonneg (a^2-b^2), sq_nonneg (b^2-c^2), sq_nonneg (a^2-c^2)]

end ThermalCrystals.Interacting

namespace ThermalCrystals.ForceBalance

/-- The mean of `4 W d` is at most four times the bound of `d` times the `L¹` norm of `W`. -/
theorem nuclearMean_bound (Λ : Lattice) {d W : Cell → ℝ} {U : ℝ}
    (hd : MemLp d ∞ μcell) (cap : ∀ᵐ x ∂μcell, |d x| ≤ U) (hW : MemLp W 2 μcell) :
    ‖nuclearMean Λ W d‖ ≤ 4*U*∫ x, |W x| ∂μcell := by
  let : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
  rw [nuclearMean_eq_haar]
  have iw := (hW.integrable (by norm_num)).norm
  have iwd := (((hW.const_mul 4).fun_mul (r:=2) hd).integrable (by norm_num)).norm
  apply (norm_integral_le_integral_norm _).trans
  rw [←integral_const_mul]
  apply integral_mono_ae iwd (iw.const_mul (4*U))
  filter_upwards [cap] with x hx
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  exact (mul_le_mul_of_nonneg_left hx (mul_nonneg (by norm_num) (abs_nonneg (W x)))).trans_eq (by ring)

end ThermalCrystals.ForceBalance
