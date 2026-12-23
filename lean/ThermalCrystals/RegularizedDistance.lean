module

public import ThermalCrystals.Defs
public import Common.Analysis.ProbeHydrogen

/-!
# The regularized distance

The function `(|x|² + r²)^(1/2)` on `ℝ³` is positive and smooth for `r > 0`. The derivatives of
its integer powers are given. -/

open MeasureTheory Filter Set Topology InnerProductSpace
open scoped ContDiff RealInnerProductSpace Laplacian

@[expose] public noncomputable section

namespace ThermalCrystals
open CoulombSystems.ProbeHydrogen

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
