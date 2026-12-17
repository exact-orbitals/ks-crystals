import ThermalCrystals.Inputs.SpectatorInterpolation

/-!
# Spectator tail and scalar readout floor

This step turns
whole-space bounds on a cut-off readout into a bound uniform in its mollifier.
The scalar floor then follows by choosing the positive-transfer cutoff explicitly.
-/

open MeasureTheory Filter Set
open scoped ContDiff ENNReal

noncomputable section
namespace ThermalCrystals

/-- The explicit large-volume floor. `D` is the
nonnegative tail constant and `A`, `B` are the two low-transfer coefficients. -/
theorem floor_from_readout {p₀ β A B D z : ℝ}
    (hp : 0 < p₀) (_hβ : 0 < β) (hA : 0 ≤ A) (hB : 0 < B)
    (hD : 0 ≤ D) (hz : 0 ≤ z)
    (hread : ∀ R ≥ 1, p₀ ≤ (A + B * Real.exp (β * R / 2)) * Real.sqrt z +
      D * R ^ (-(1 / 4 : ℝ))) :
    let R := max 1 ((4 * D / p₀) ^ 4)
    let m := ((p₀ / 2) / (A + B * Real.exp (β * R / 2))) ^ 2
    0 < m ∧ m ≤ z := by
  intro R m
  have hR : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hratio : 0 ≤ 4 * D / p₀ := by positivity
  have hroot : 4 * D / p₀ ≤ R ^ (1 / 4 : ℝ) := by
    have hpow : (4 * D / p₀) ^ 4 ≤ R := le_max_right _ _
    have h := Real.rpow_le_rpow (by positivity) hpow (by norm_num : 0 ≤ (1 / 4 : ℝ))
    have heq : ((4 * D / p₀) ^ 4) ^ (1 / 4 : ℝ) = 4 * D / p₀ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hratio]
      norm_num
    rwa [heq] at h
  have htail : D * R ^ (-(1 / 4 : ℝ)) ≤ p₀ / 4 := by
    rw [Real.rpow_neg hRpos.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity :
      0 < R ^ (1 / 4 : ℝ))]
    have h := (div_le_iff₀ hp).mp hroot
    nlinarith only [h]
  let K := A + B * Real.exp (β * R / 2)
  have hK : 0 < K := add_pos_of_nonneg_of_pos hA (mul_pos hB (Real.exp_pos _))
  have h := hread R hR
  change p₀ ≤ K * Real.sqrt z + D * R ^ (-(1 / 4 : ℝ)) at h
  have hquot : (p₀ / 2) / K ≤ Real.sqrt z := by
    apply (div_le_iff₀ hK).mpr
    linarith only [hp, htail, h]
  change 0 < ((p₀ / 2) / K) ^ 2 ∧ ((p₀ / 2) / K) ^ 2 ≤ z
  refine ⟨by positivity, ?_⟩
  simpa only [Real.sq_sqrt hz] using
    pow_le_pow_left₀ (by positivity : 0 ≤ (p₀ / 2) / K) hquot 2

end ThermalCrystals
