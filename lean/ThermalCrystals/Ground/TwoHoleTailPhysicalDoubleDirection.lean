import ThermalCrystals.Ground.TwoHoleTailYShiftRow

/-! Four-corner bound for the drift direction. Only the two
endpoints have denominators. The intermediate points may be zero. -/

noncomputable section

open scoped InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

private theorem radius_edge (p h : Phys) : |‖p+h‖ - ‖p‖| ≤ ‖h‖ := by
  simpa only [add_sub_cancel_left] using abs_norm_sub_norm_le (p+h) p

private theorem radius_corners (y h k : Phys) :
    |(‖y‖ - ‖y+h‖) - (‖y+k‖ - ‖y+h+k‖)| * ‖y+h+k‖ ≤ 4 * ‖h‖ * ‖k‖ := by
  have energy : ‖y‖^2 + ‖y+h+k‖^2 - ‖y+h‖^2 - ‖y+k‖^2 = 2 * ⟪h,k⟫_ℝ := by
    simp only [norm_add_sq_real, inner_add_left]
    ring
  have prod :
      ((‖y‖ - ‖y+h‖) - (‖y+k‖ - ‖y+h+k‖)) * (‖y‖ + ‖y+h+k‖) =
      2 * ⟪h,k⟫_ℝ - (‖y+h‖-‖y‖)*(‖y+h+k‖-‖y+h‖) - (‖y+k‖-‖y‖)*(‖y+h+k‖-‖y+k‖) := by
    rw [← energy]
    ring
  have e := radius_edge (y+k) h
  rw [show y+k+h = y+h+k by abel] at e
  have bh : |(‖y+h‖-‖y‖)*(‖y+h+k‖-‖y+h‖)| ≤ ‖h‖*‖k‖ := by
    rw [abs_mul]
    exact mul_le_mul (radius_edge y h) (radius_edge (y+h) k) (abs_nonneg _) (norm_nonneg _)
  have bk : |(‖y+k‖-‖y‖)*(‖y+h+k‖-‖y+k‖)| ≤ ‖k‖*‖h‖ := by
    rw [abs_mul]
    exact mul_le_mul (radius_edge y k) e (abs_nonneg _) (norm_nonneg _)
  have bi : |2 * ⟪h,k⟫_ℝ| ≤ 2 * (‖h‖*‖k‖) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm h k) (by norm_num)
  have sub (x t : ℝ) : |x-t| ≤ |x| + |t| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le x t
  calc
    _ ≤ |(‖y‖ - ‖y+h‖) - (‖y+k‖ - ‖y+h+k‖)| * (‖y‖ + ‖y+h+k‖) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (abs_nonneg _)
    _ ≤ _ := by
      rw [← abs_of_nonneg (add_nonneg (norm_nonneg y) (norm_nonneg (y+h+k))), ← abs_mul, prod]
      refine (sub _ _).trans ((add_le_add ((sub _ _).trans (add_le_add bi bh)) bk).trans_eq ?_)
      ring

def physicalUnit (z : Phys) : Phys := ‖z‖⁻¹ • z

private theorem radius_unit (z : Phys) : ‖z‖ • physicalUnit z = z := by
  by_cases hz : z = 0
  · subst z
    simp
  · rw [physicalUnit, smul_smul, mul_inv_cancel₀ ((norm_pos_iff.mpr hz).ne'), one_smul]

private theorem weighted_edge (z p : Phys) (hz : z ≠ 0) (a : ℝ) {H K : ℝ}
    (ha : |a| ≤ H) (hk : ‖p-z‖ ≤ K) :
    ‖a • (physicalUnit p - physicalUnit z)‖ * ‖z‖ ≤ H * (2*K) := by
  rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  have e := (le_div_iff₀ (norm_pos_iff.mpr hz)).mp (norm_unit_sub_le (p := p) hz)
  exact mul_le_mul ha (e.trans (mul_le_mul_of_nonneg_left hk (by norm_num)))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ((abs_nonneg _).trans ha)

/-- The mixed direction difference is bounded by the product of
the two shift lengths divided by the two endpoint radii. -/
theorem physical_double_direction (y h k : Phys) (hy : y ≠ 0) (hz : y+h+k ≠ 0) :
    ‖(physicalUnit y - physicalUnit (y+h)) -
      (physicalUnit (y+k) - physicalUnit (y+h+k))‖ ≤
      8 * ‖h‖ * ‖k‖ / (‖y‖ * ‖y+h+k‖) := by
  let z := y+h+k
  let V := (physicalUnit y - physicalUnit (y+h)) - (physicalUnit (y+k) - physicalUnit z)
  let A := (‖y+h‖-‖y‖) • (physicalUnit (y+h) - physicalUnit z)
  let B := (‖y+k‖-‖y‖) • (physicalUnit (y+k) - physicalUnit z)
  let C := ((‖y‖-‖y+h‖) - (‖y+k‖-‖z‖)) • physicalUnit z
  have prod : ‖y‖ • V = A + B - C := by
    calc
      _ = ((‖y‖ • physicalUnit y - ‖y+h‖ • physicalUnit (y+h)) -
          (‖y+k‖ • physicalUnit (y+k) - ‖z‖ • physicalUnit z)) + (A+B-C) := by
        unfold V A B C
        module
      _ = _ := by
        simp only [radius_unit]
        unfold z
        abel
  have hA : ‖A‖ * ‖z‖ ≤ ‖h‖ * (2*‖k‖) := by
    apply weighted_edge z (y+h) hz _ (radius_edge y h)
    rw [show y+h-z = -k by unfold z; abel, norm_neg]
  have hB : ‖B‖ * ‖z‖ ≤ ‖k‖ * (2*‖h‖) := by
    apply weighted_edge z (y+k) hz _ (radius_edge y k)
    rw [show y+k-z = -h by unfold z; abel, norm_neg]
  have hC : ‖C‖ * ‖z‖ ≤ 4 * ‖h‖ * ‖k‖ := by
    have unit : ‖physicalUnit z‖ = 1 := by
      rw [physicalUnit, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ((norm_pos_iff.mpr hz).ne')]
    unfold C
    rw [norm_smul, Real.norm_eq_abs, unit, mul_one]
    exact radius_corners y h k
  apply (le_div_iff₀ (mul_pos (norm_pos_iff.mpr hy) (norm_pos_iff.mpr hz))).mpr
  calc
    ‖V‖ * (‖y‖ * ‖z‖) = ‖‖y‖ • V‖ * ‖z‖ := by rw [norm_smul, norm_norm]; ring
    _ ≤ (‖A‖ + ‖B‖ + ‖C‖) * ‖z‖ := by
      rw [prod]
      exact mul_le_mul_of_nonneg_right
        ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) (norm_nonneg _)
    _ ≤ _ := by rw [add_mul, add_mul]; linarith

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
