module

public import ThermalCrystals.Ground.RotationGroup
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Displacement of the twist and support of the weight -/

@[expose] public noncomputable section
open MeasureTheory Set Metric

namespace ThermalCrystals.Ground.Transport
open Interacting

/-- Exact chord length for a rotation about the third coordinate axis. -/
theorem localTwist_chord (ℓ t : ℝ) (f : Phys → ℝ) (z : Phys) :
    ‖localTwist ℓ t f z - z‖ ^ 2 =
      2 * (1 - Real.cos ((t / ℓ) * f z)) * (z 0 ^ 2 + z 1 ^ 2) := by
  let a := (t / ℓ) * f z
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  change (Real.cos a * z 0 - Real.sin a * z 1 - z 0) ^ 2 +
    (Real.sin a * z 0 + Real.cos a * z 1 - z 1) ^ 2 + (z 2 - z 2) ^ 2 =
      2 * (1 - Real.cos a) * (z 0 ^ 2 + z 1 ^ 2)
  linear_combination (z 0 ^ 2 + z 1 ^ 2) * Real.sin_sq_add_cos_sq a

/-- The displacement is at most `t` on the unit ball, uniformly in the scale. -/
theorem twistDisplacement_le {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 ≤ t)
    {f : Phys → ℝ} {z : Phys} (hf : |f z| ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖twistDisplacement ℓ t f z‖ ≤ t := by
  let a := (t / ℓ) * f z
  have ha : |a| ≤ t / ℓ := by
    rw [show a = (t / ℓ) * f z from rfl, abs_mul, abs_of_nonneg (div_nonneg ht hℓ.le)]
    exact mul_le_of_le_one_right (div_nonneg ht hℓ.le) hf
  have hxy : z 0 ^ 2 + z 1 ^ 2 ≤ 1 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg z) hz 2
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hsq
    nlinarith [sq_nonneg (z 2)]
  have hchord : ‖localTwist ℓ t f z - z‖ ≤ |a| := by
    rw [← sq_le_sq₀ (norm_nonneg _) (abs_nonneg a), sq_abs, localTwist_chord]
    calc
      _ ≤ a ^ 2 * (z 0 ^ 2 + z 1 ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        change 2 * (1 - Real.cos a) ≤ a ^ 2
        linarith [Real.one_sub_sq_div_two_le_cos (x := a)]
      _ ≤ a ^ 2 := mul_le_of_le_one_right (sq_nonneg a) hxy
  rw [twistDisplacement, norm_smul, Real.norm_of_nonneg hℓ.le]
  exact (mul_le_mul_of_nonneg_left (hchord.trans ha) hℓ.le).trans_eq
    (mul_div_cancel₀ t hℓ.ne')

/-- The scaled weight is supported between the radii `D / 2` and `D`. -/
theorem scaledCutoff_annulus {ψ ρv : Phys → ℝ} {c x : Phys} {D : ℝ} (hD : 0 < D)
    (hψ : ∀ u, ψ u ≠ 0 → 1 / 2 < ‖u‖ ∧ ‖u‖ < 1)
    (hw : ψ (D⁻¹ • (x - c)) * ρv x ≠ 0) :
    D / 2 < ‖x - c‖ ∧ ‖x - c‖ < D := by
  have hn : ψ (D⁻¹ • (x - c)) ≠ 0 := fun he => hw (by rw [he, zero_mul])
  have h := hψ _ hn
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hD.le), lt_inv_mul_iff₀ hD,
    inv_mul_lt_iff₀ hD] at h
  constructor <;> linarith [h.1, h.2]

end ThermalCrystals.Ground.Transport
