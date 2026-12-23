module

public import ThermalCrystals.Ground.FrequencyCountBound

/-!
# The contact limit of the Gaussian mass

For a continuous density `u` on the primitive cell and a physical centre `c`, write
`M(r) = densityGaussMass Λ u c r = ∫ k_r(x) u(c + x) dx` with `k_r(x) = exp(-|x|²/(2r²))`.
Then `M(r)/r³ → (2π)^{3/2} u(c)` as `r → 0⁺` (`gaussMass_div_cube`). The substitution `x = r ξ`
gives `M(r)/r³ = ∫ k_1(ξ) u(c + r ξ) dξ`; dominated convergence (the density is bounded on the
compact cell) and `∫ k_1 = (2π)^{3/2}` give the limit.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology

namespace ThermalCrystals.Ground

variable {Λ : Lattice}

/-- The Gaussian weight is invariant under the joint scaling `x = r ξ`, `r ↦ 1`. -/
private theorem contactDegree_gaussKernel_smul {r : ℝ} (hr : 0 < r) (ξ : Phys) :
    gaussKernel r (r • ξ) = gaussKernel 1 ξ := by
  unfold gaussKernel
  congr 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow]
  field_simp

/-- The substitution `x = r ξ`: `M(r)/r³ = ∫ k_1(ξ) u(c + r ξ) dξ` for `r > 0`. -/
private theorem contactDegree_mass_div_cube_eq (u : Cell → ℝ) (c : Phys) {r : ℝ} (hr : 0 < r) :
    densityGaussMass Λ u c r / r ^ 3 =
      ∫ ξ : Phys, gaussKernel 1 ξ * u (greenProjection Λ (c + r • ξ)) := by
  have hd : Module.finrank ℝ Phys = 3 := by simp
  have h := Measure.integral_comp_smul (volume : Measure Phys)
    (fun x : Phys => gaussKernel r x * u (greenProjection Λ (c + x))) r
  rw [hd] at h
  simp only [contactDegree_gaussKernel_smul hr] at h
  rw [h, densityGaussMass, smul_eq_mul, abs_of_pos (inv_pos.2 (pow_pos hr 3)), div_eq_inv_mul]

/-- **Contact limit of the Gaussian mass**: `M(r)/r³ → (2π)^{3/2} u(c)` as `r → 0⁺`, for a
continuous density `u` on the primitive cell. -/
theorem gaussMass_div_cube (u : Cell → ℝ) (hu : Continuous u) (c : Phys) :
    Tendsto (fun r => densityGaussMass Λ u c r / r ^ 3) (𝓝[>] 0)
      (𝓝 ((2 * Real.pi) ^ (3 / 2 : ℝ) * u (greenProjection Λ c))) := by
  let U : C(Cell, ℝ) := ⟨u, hu⟩
  have hk1 : Integrable (fun ξ : Phys => gaussKernel 1 ξ) := integrable_gaussKernel one_pos
  have hcont : ∀ r : ℝ, Continuous fun ξ : Phys => u (greenProjection Λ (c + r • ξ)) := fun r =>
    hu.comp ((continuous_greenProjection_add Λ c).comp (continuous_const_smul r))
  have hlim : Tendsto (fun r : ℝ => ∫ ξ : Phys, gaussKernel 1 ξ * u (greenProjection Λ (c + r • ξ)))
      (𝓝[>] 0) (𝓝 (∫ ξ : Phys, gaussKernel 1 ξ * u (greenProjection Λ c))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ => gaussKernel 1 ξ * ‖U‖)
      (Eventually.of_forall fun r =>
        hk1.aestronglyMeasurable.mul (hcont r).aestronglyMeasurable)
      (Eventually.of_forall fun r => ae_of_all _ fun ξ => ?_) (hk1.mul_const _)
      (ae_of_all _ fun ξ => ?_)
    · rw [norm_mul, Real.norm_of_nonneg (gaussKernel_pos 1 ξ).le]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm U _)
        (gaussKernel_pos 1 ξ).le
    · have h0 : Continuous fun r : ℝ => u (greenProjection Λ (c + r • ξ)) :=
        hu.comp ((continuous_greenProjection_add Λ c).comp (continuous_id.smul continuous_const))
      have h1 := (h0.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simp only [zero_smul, add_zero] at h1
      exact h1.const_mul _
  have hval : ∫ ξ : Phys, gaussKernel 1 ξ * u (greenProjection Λ c) =
      (2 * Real.pi) ^ (3 / 2 : ℝ) * u (greenProjection Λ c) := by
    rw [integral_mul_const, integral_gaussKernel one_pos, one_pow, mul_one]
  rw [← hval]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (contactDegree_mass_div_cube_eq u c hr).symm

end ThermalCrystals.Ground
