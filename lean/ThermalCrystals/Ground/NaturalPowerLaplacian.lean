module

public import ThermalCrystals.Ground.RadialPowerLaplacian
public import ThermalCrystals.Defs

/-! # The Laplacians of natural powers of the distance, alone and times a linear function -/

@[expose] public noncomputable section
open InnerProductSpace
open scoped Laplacian ContDiff
namespace ThermalCrystals.Ground.FactorizedCorner

/-- The Laplacian of `|x|^k` in dimension `n`. -/
theorem laplacian_norm_pow {n : ℕ} {x : Euclid n} (hx : x ≠ 0) {k : ℕ} (hk : 2 ≤ k) :
    (Δ (fun z : Euclid n => ‖z‖^k)) x = k*((k:ℝ)+n-2)*‖x‖^(k-2) := by
  have he : (k:ℝ)-2 = ((k-2:ℕ):ℝ) := by simp [Nat.cast_sub hk]
  simpa only [he,Real.rpow_natCast] using laplacian_radial_power (k:ℝ) hx

/-- The Laplacian of `|y|^k v(y)` in dimension three, for a linear function `v`. -/
theorem laplacian_norm_pow_mul_linear (v : Euclid 3 →L[ℝ] ℝ) {y : Euclid 3} (hy : y ≠ 0) {k : ℕ} (hk : 2 ≤ k) :
    (Δ (fun z : Euclid 3 => ‖z‖^k*v z)) y = k*((k:ℝ)+3)*‖y‖^(k-2)*v y := by
  have he : (k:ℝ)-2 = ((k-2:ℕ):ℝ) := by simp [Nat.cast_sub hk]
  simpa only [he,Real.rpow_natCast] using laplacian_solid_dipole_power (k:ℝ) v hy

end ThermalCrystals.Ground.FactorizedCorner
