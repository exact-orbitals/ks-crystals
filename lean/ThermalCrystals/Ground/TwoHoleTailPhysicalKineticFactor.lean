import ThermalCrystals.Ground.PhysicalConormalGate

/-! Kinetic multiplier factorization, without the physical graph-norm estimate. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain LiftRegularity

variable {Λ : Lattice} {l n : ℕ} {hl : 1≤l}

local notation "L" => Λ.supercell l hl

/-- Column multipliers compose by pointwise products of their symbols. -/
theorem columnMult_apply_of_symbol_factor {a b c : Rep n} (fac : ∀ q, a q * b q = c q) (v : ColumnSpace' L n) :
    twoHoleColumnMult L a (twoHoleColumnMult L b v) = twoHoleColumnMult L c v := by
  apply Lp.ext
  filter_upwards [twoHoleColumnMult_ae a (twoHoleColumnMult L b v), twoHoleColumnMult_ae b v,
    twoHoleColumnMult_ae c v] with p ha hb hc
  rw [ha, hb, hc, ← mul_assoc, ← Complex.ofReal_mul, fac]

/-- A column multiplier with symbol bounded by one is a contraction. -/
theorem norm_twoHoleColumnMult_le_one {a : Rep n} (range : ∀ q, |a q| ≤ 1) :
    ‖twoHoleColumnMult L a‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [twoHoleColumnMult_ae a v] with p hp
  rw [hp, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (range _) (norm_nonneg _)

end ThermalCrystals.Ground.GroundCell
