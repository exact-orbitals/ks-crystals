module

public import ThermalCrystals.Ground.LocalTwistGeometry
public import ThermalCrystals.Ground.AveragedRotationFreeze

/-! # Average over the centres of the rotations

The change of variables from the centre of the rotation to its position relative to the point, and
the powers of `D` in the averaged energy bound. -/

@[expose] public noncomputable section
open Filter MeasureTheory Metric Set

namespace ThermalCrystals.Ground.AveragedRotation

open Transport

/-- The local rotation with centre `a` and orientation `ω`. -/
def compactTwistAt (ℓ t : ℝ) (f : Phys → ℝ) (a : Phys) (ω : RotationGroup) (x : Phys) :
    Phys :=
  x + rotationAction ω (twistDisplacement ℓ t f
    (ℓ⁻¹ • (rotationAction ω).symm (x - a)))

theorem twistDisplacement_zero_of_profile_eq_zero (ℓ t : ℝ)
    (f : Phys → ℝ) (z : Phys) (hz : f z = 0) : twistDisplacement ℓ t f z = 0 := by
  have hTw : localTwist ℓ t f z = z := by
    ext i
    fin_cases i <;> simp [localTwist, hz]
  rw [twistDisplacement, hTw, sub_self, smul_zero]

/-- At the point `x`, the rotation centred at `x - ℓ • ω z` displaces by `ω (d z)`, where `d` is
the displacement of the twist. -/
theorem compactTwistAt_recentre {ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℝ) (f : Phys → ℝ)
    (x z : Phys) (ω : RotationGroup) :
    compactTwistAt ℓ t f (x - ℓ • rotationAction ω z) ω x =
      x + rotationAction ω (twistDisplacement ℓ t f z) := by
  have he : x - (x - ℓ • rotationAction ω z) = ℓ • rotationAction ω z := by abel
  rw [compactTwistAt, he, map_smul, LinearIsometryEquiv.symm_apply_apply, inv_smul_smul₀ hℓ.ne']

theorem centre_integral_change (g : Phys → ℝ) (x : Phys) (ω : RotationGroup)
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∫ z, g (x - ℓ • rotationAction ω z)) = (ℓ ^ 3)⁻¹ * ∫ a, g a := by
  let R := rotationAction ω
  rw [R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding (fun y => g (x - ℓ • y))]
  simp_rw [sub_eq_add_neg, ← neg_smul]
  rw [Measure.integral_comp_smul volume (fun y : Phys => g (x + y)) (-ℓ),
    finrank_euclideanSpace_fin, smul_eq_mul, abs_inv, abs_pow, abs_neg, abs_of_pos hℓ,
    integral_add_left_eq_self]

/-- With `ℓ = D ^ (4 / 5)` and `0 ≤ t ≤ 1`, the number of centres `(D / ℓ) ^ 3` times the energy
increment of one rotation is at most a constant times `D ^ (14 / 5)`. -/
theorem compactTwist_variational_scale {D t P Q : ℝ} (hD : 1 ≤ D)
    (ht₁ : t ≤ 1) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    let ℓ := D ^ (4 / 5 : ℝ)
    (D / ℓ) ^ 3 * (P + Q * (t / ℓ) * D ^ 3) ≤ (P + Q) * D ^ (14 / 5 : ℝ) := by
  intro ℓ
  have hp : 0 < D := zero_lt_one.trans_le hD
  have hℓ : 0 < ℓ := Real.rpow_pos_of_pos hp _
  have hMass : (D / ℓ) ^ 3 = D ^ (3 / 5 : ℝ) := by
    change (D / D ^ (4 / 5 : ℝ)) ^ 3 = _
    rw [div_pow, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_natCast D 3,
      ← Real.rpow_sub hp]
    congr 1
    norm_num
  have hPower : D ^ (3 / 5 : ℝ) * (D ^ 3 / ℓ) = D ^ (14 / 5 : ℝ) := by
    change D ^ (3 / 5 : ℝ) * (D ^ 3 / D ^ (4 / 5 : ℝ)) = _
    rw [← Real.rpow_natCast D 3, ← Real.rpow_sub hp, ← Real.rpow_add hp]
    congr 1
    norm_num
  rw [hMass]
  calc
    _ = P * D ^ (3 / 5 : ℝ) + Q * t * (D ^ (3 / 5 : ℝ) * (D ^ 3 / ℓ)) := by ring
    _ ≤ _ := by
      rw [hPower, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hD (by norm_num)) hP)
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hQ ht₁) (by positivity))

end ThermalCrystals.Ground.AveragedRotation
