module

public import ThermalCrystals.Ground.GaussianHilbertPairingVolume
public import ThermalCrystals.Defs

/-!
# Annular tests with an angular factor
-/

@[expose] public noncomputable section
open MeasureTheory Metric
open scoped ENNReal Topology

namespace ThermalCrystals.Ground

local notation "μ" => degreeGaussianMeasure

/-- A compact radial cutoff times a radial monomial times a continuous function of the direction is
a Gaussian `L²` function. -/
theorem gaussianAnnular_direction_memLp {a b : ℝ} (hb : 0 ≤ b)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hsupp : tsupport ψ ⊆ Set.Icc a b)
    (hbound : ∀ t, 0 ≤ ψ t ∧ ψ t ≤ 1) (m : ℕ) {Y : Phys → ℝ} (hY : Continuous Y) :
    MemLp (fun x : Phys => ψ ‖x‖ * ‖x‖ ^ m * Y (‖x‖⁻¹ • x)) 2 μ := by
  let : IsFiniteMeasure μ := degreeGaussianMeasure_finite
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : Phys) 1).exists_bound_of_continuousOn
    hY.continuousOn
  let C : ℝ := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  refine (memLp_const (b ^ m * C)).mono' ?_ (ae_of_all _ fun x => ?_)
  · exact (show Measurable (fun x : Phys => ψ ‖x‖ * ‖x‖ ^ m * Y (‖x‖⁻¹ • x)) by
      fun_prop).aestronglyMeasurable
  have hYx : ‖Y (‖x‖⁻¹ • x)‖ ≤ C := by
    apply le_trans (hC₀ _ ?_) (le_max_left _ _)
    rw [mem_closedBall, dist_zero_right]
    by_cases hx : ‖x‖ = 0
    · simp [hx]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ hx]
  by_cases h0 : ψ ‖x‖ = 0
  · simp only [h0, zero_mul, norm_zero]
    exact mul_nonneg (pow_nonneg hb _) hC
  have hbx : ‖x‖ ≤ b := (hsupp (subset_tsupport ψ h0)).2
  have hψx := hbound ‖x‖
  calc
    ‖ψ ‖x‖ * ‖x‖ ^ m * Y (‖x‖⁻¹ • x)‖ =
        ψ ‖x‖ * ‖x‖ ^ m * ‖Y (‖x‖⁻¹ • x)‖ := by
      rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg hψx.1, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    _ ≤ b ^ m * C := by
      refine mul_le_mul ?_ hYx (norm_nonneg _) (pow_nonneg hb _)
      calc
        _ ≤ ‖x‖ ^ m := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hψx.2
            (pow_nonneg (norm_nonneg x) m)
        _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) hbx _

end ThermalCrystals.Ground
