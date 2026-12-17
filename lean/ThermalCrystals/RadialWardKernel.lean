import ThermalCrystals.Defs

/-!
# The regularized distance

For `r > 0` in Euclidean dimension three (`Phys := EuclideanSpace ℝ (Fin 3)`), let
`regDist r x = (‖x‖² + r²)^(1/2)`. This module proves that it is positive and smooth
(`regDist_pos`, `contDiff_regDist`) and gives the derivative of `regDist r` and of its integer
powers (`hasFDerivAt_regDist`, `hasFDerivAt_regDist_zpow`).
-/

open MeasureTheory Filter Set Topology InnerProductSpace
open scoped ContDiff RealInnerProductSpace Laplacian

noncomputable section

namespace ThermalCrystals

/-! ## 1. Regularized distance and its Cartesian Hessian -/

/-- Regularized Euclidean distance `φ(x) = (‖x‖² + r²)^(1/2)` for `r > 0` on `ℝ³`. -/
def regDist (r : ℝ) (x : Phys) : ℝ :=
  Real.sqrt (‖x‖ ^ 2 + r ^ 2)

theorem regDist_pos {r : ℝ} (hr : 0 < r) (x : Phys) : 0 < regDist r x :=
  Real.sqrt_pos.mpr (by positivity)

theorem contDiff_regDist {r : ℝ} (hr : 0 < r) : ContDiff ℝ ∞ (regDist r) := by
  have hbase : ContDiff ℝ ∞ (fun x : Phys => ‖x‖ ^ 2 + r ^ 2) :=
    (contDiff_norm_sq ℝ).add contDiff_const
  exact hbase.sqrt fun x => (by positivity : ‖x‖ ^ 2 + r ^ 2 ≠ 0)

theorem hasFDerivAt_regDist {r : ℝ} (hr : 0 < r) (x : Phys) :
    HasFDerivAt (regDist r) ((regDist r x)⁻¹ • innerSL ℝ x) x := by
  have hsq : HasFDerivAt (fun y : Phys => ‖y‖ ^ 2 + r ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    have h0 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const (r ^ 2)
    simpa only [← Nat.cast_smul_eq_nsmul ℝ 2, Nat.cast_ofNat] using h0
  have hsqrt := hsq.sqrt (by positivity : ‖x‖ ^ 2 + r ^ 2 ≠ 0)
  have hcoef : (1 / (2 * regDist r x)) • ((2 : ℝ) • innerSL ℝ x) =
      (regDist r x)⁻¹ • innerSL ℝ x := by
    ext v
    have hpos : regDist r x ≠ 0 := (regDist_pos hr x).ne'
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
    field_simp [hpos]
  rwa [← hcoef]

theorem hasFDerivAt_regDist_zpow {r : ℝ} (hr : 0 < r) (k : ℤ) (x : Phys) :
    HasFDerivAt (fun y : Phys => (regDist r y) ^ k)
      (((k : ℝ) * (regDist r x) ^ (k - 2)) • innerSL ℝ x) x := by
  have hpos : regDist r x ≠ 0 := (regDist_pos hr x).ne'
  have hz : HasFDerivAt (fun y : Phys => (regDist r y) ^ k)
      (((k : ℝ) * (regDist r x) ^ (k - 1)) • ((regDist r x)⁻¹ • innerSL ℝ x)) x :=
    (hasDerivAt_zpow k (regDist r x) (Or.inl hpos)).comp_hasFDerivAt x (hasFDerivAt_regDist hr x)
  have hcoef : ((k : ℝ) * (regDist r x) ^ (k - 1)) • ((regDist r x)⁻¹ • innerSL ℝ x) =
      ((k : ℝ) * (regDist r x) ^ (k - 2)) • innerSL ℝ x := by
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
    have hpow : (regDist r x) ^ (k - 1) * (regDist r x)⁻¹ = (regDist r x) ^ (k - 2) := by
      rw [← zpow_neg_one, ← zpow_add₀ hpos]
      congr 1
      ring
    calc
      (k : ℝ) * (regDist r x) ^ (k - 1) * ((regDist r x)⁻¹ * ⟪x, v⟫_ℝ)
          = (k : ℝ) * ((regDist r x) ^ (k - 1) * (regDist r x)⁻¹) * ⟪x, v⟫_ℝ := by ring
      _ = (k : ℝ) * (regDist r x) ^ (k - 2) * ⟪x, v⟫_ℝ := by rw [hpow]
  rwa [← hcoef]

end ThermalCrystals
