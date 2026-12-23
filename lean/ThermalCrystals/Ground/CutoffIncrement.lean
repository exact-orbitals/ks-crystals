module

public import ThermalCrystals.Ground.AveragedRotationWeights

/-! # Variation of the scaled cutoff -/

@[expose] public noncomputable section
open MeasureTheory Metric Set

namespace ThermalCrystals.Ground.AveragedRotation
open Transport

/-- Shifting the scaled cutoff by `s` changes it by at most a constant times `‖s‖ / D`, uniformly
in the centre and the scale. -/
theorem uniform_shift_increment (ψ : Phys → ℝ) (hSmooth : ContDiff ℝ 1 ψ)
    (hSupport : ∀ u, ψ u ≠ 0 → 1 / 2 < ‖u‖ ∧ ‖u‖ < 1) :
    ∃ Ccut ≥ (0 : ℝ), ∀ (c : Phys) (D : ℝ), 0 < D →
      ∀ x s : Phys, |ψ (D⁻¹ • ((x - s) - c)) - ψ (D⁻¹ • (x - c))| ≤
        Ccut * (‖s‖ / D) := by
  have hCompact : HasCompactSupport ψ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Phys) 1) ?_
    intro x hx
    simpa only [mem_closedBall, dist_zero_right] using (hSupport x hx).2.le
  obtain ⟨K, hLip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hCompact hSmooth (by simp)
  refine ⟨K, K.coe_nonneg, ?_⟩
  intro c D hD x s
  rw [← Real.norm_eq_abs]
  refine (hLip.norm_sub_le _ _).trans_eq ?_
  rw [← smul_sub, show ((x - s) - c) - (x - c) = -s by abel, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hD.le), norm_neg, div_eq_inv_mul]

/-- For large `D`, shifts of the scaled cutoff by vectors of length at most `ℓ = D ^ (4 / 5)` change
it by at most a constant times `ℓ / D`, and only inside the annulus. -/
theorem uniform_cutoff_increment (ψ : Phys → ℝ) (hSmooth : ContDiff ℝ 1 ψ)
    (hRange : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hSupport : ∀ u, ψ u ≠ 0 → 1 / 2 < ‖u‖ ∧ ‖u‖ < 1) :
    ∃ Ccut ≥ (0 : ℝ), ∀ (c : Phys) (D : ℝ), 1024 ≤ D →
      let ℓ := D ^ (4 / 5 : ℝ)
      let ψD := fun x : Phys => ψ (D⁻¹ • (x - c))
      let annulus := {x : Phys | D / 4 < ‖x - c‖ ∧ ‖x - c‖ < 3 * D / 2}
      ∀ᵐ z ∂(volume.restrict (ball (0 : Phys) 1)), ∀ᵐ ω ∂rotationHaar, ∀ x,
        |ψD (x - ℓ • rotationAction ω z) - ψD x| ≤ Ccut * (ℓ / D) ∧
          (x ∉ annulus → ψD (x - ℓ • rotationAction ω z) = ψD x) := by
  obtain ⟨Ccut, hCcut, hshift⟩ := uniform_shift_increment ψ hSmooth hSupport
  refine ⟨Ccut, hCcut, ?_⟩
  intro c D hlarge ℓ ψD annulus
  have hD : 0 < D := by linarith
  obtain ⟨_, _, _, _, _, hfreeze⟩ := scaledCutoff_properties c hD
    (scaledCutoff_scale_le_quarter hlarge) ψ hSmooth hRange hSupport
  filter_upwards [ae_restrict_mem measurableSet_ball, hfreeze] with z hz hzω
  filter_upwards [hzω] with ω hω
  intro x
  refine ⟨?_, (hω x).2⟩
  have hℓ : 0 ≤ ℓ := (Real.rpow_pos_of_pos hD _).le
  have hnorm : ‖ℓ • rotationAction ω z‖ ≤ ℓ := by
    rw [norm_smul, Real.norm_of_nonneg hℓ, (rotationAction ω).norm_map]
    exact mul_le_of_le_one_right hℓ (mem_ball_zero_iff.mp hz).le
  exact (hshift c D hD x (ℓ • rotationAction ω z)).trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnorm hD.le) hCcut)

end ThermalCrystals.Ground.AveragedRotation
