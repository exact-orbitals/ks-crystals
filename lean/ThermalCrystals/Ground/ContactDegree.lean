import ThermalCrystals.Ground.FrequencyCountBound

/-!
# Contact limit of the Gaussian mass and the degree at a zero

For a continuous density `u` on the primitive cell and a physical centre `c`, write
`M(r) = densityGaussMass Λ u c r = ∫ k_r(x) u(c + x) dx` with `k_r(x) = exp(-|x|²/(2r²))`.

* `gaussMass_div_cube`: `M(r)/r³ → (2π)^{3/2} u(c)` as `r → 0⁺`. The substitution `x = r ξ`
  gives `M(r)/r³ = ∫ k_1(ξ) u(c + r ξ) dξ`; dominated convergence (the density is bounded on the
  compact cell) and `∫ k_1 = (2π)^{3/2}` give the limit.
* `degree_pos_of_zero`: at a zero of `u`, a positive limit of
  `M(r)/r^{3+2ℓ}` forces `ℓ > 0`. If `ℓ ≤ 0`, then `|M(r)/r^{3+2ℓ}| ≤ |M(r)/r³|` for `r ≤ 1`,
  and the right side tends to `0`.
* `one_le_degree_of_zero`: the same for an integer degree `m`, so `1 ≤ m`.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology

namespace ThermalCrystals.Ground

open private greenProjection_openQuotient from ThermalCrystals.GreenLocalRepresentative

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

/-- The lattice projection read from the centre `c` is continuous. -/
private theorem contactDegree_continuous_shift (Λ : Lattice) (c : Phys) :
    Continuous fun x : Phys => greenProjection Λ (c + x) :=
  (greenProjection_openQuotient Λ).continuous.comp (continuous_const.add continuous_id)

/-- **Contact limit of the Gaussian mass**: `M(r)/r³ → (2π)^{3/2} u(c)` as `r → 0⁺`, for a
continuous density `u` on the primitive cell. -/
theorem gaussMass_div_cube (u : Cell → ℝ) (hu : Continuous u) (c : Phys) :
    Tendsto (fun r => densityGaussMass Λ u c r / r ^ 3) (𝓝[>] 0)
      (𝓝 ((2 * Real.pi) ^ (3 / 2 : ℝ) * u (greenProjection Λ c))) := by
  let U : C(Cell, ℝ) := ⟨u, hu⟩
  have hk1 : Integrable (fun ξ : Phys => gaussKernel 1 ξ) := integrable_gaussKernel one_pos
  have hcont : ∀ r : ℝ, Continuous fun ξ : Phys => u (greenProjection Λ (c + r • ξ)) := fun r =>
    hu.comp ((contactDegree_continuous_shift Λ c).comp (continuous_const_smul r))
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
        hu.comp ((contactDegree_continuous_shift Λ c).comp (continuous_id.smul continuous_const))
      have h1 := (h0.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simp only [zero_smul, add_zero] at h1
      exact h1.const_mul _
  have hval : ∫ ξ : Phys, gaussKernel 1 ξ * u (greenProjection Λ c) =
      (2 * Real.pi) ^ (3 / 2 : ℝ) * u (greenProjection Λ c) := by
    rw [integral_mul_const, countBound_integral_gaussKernel one_pos, one_pow, mul_one]
  rw [← hval]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (contactDegree_mass_div_cube_eq u c hr).symm

/-- At a zero of the continuous limit density, a positive finite limit
of `A(r) = M(r)/r^{3+2ℓ}` as `r → 0⁺` forces `ℓ > 0`. -/
theorem degree_pos_of_zero (u : Cell → ℝ) (hu : Continuous u) (c : Phys)
    (hz : u (greenProjection Λ c) = 0) (ℓ A₀ : ℝ) (hA : 0 < A₀)
    (hlim : Tendsto (fun r => densityGaussMass Λ u c r / r ^ (3 + 2 * ℓ)) (𝓝[>] 0) (𝓝 A₀)) :
    0 < ℓ := by
  by_contra hℓ'
  have hℓ : ℓ ≤ 0 := not_lt.1 hℓ'
  have hcube := gaussMass_div_cube (Λ := Λ) u hu c
  rw [hz, mul_zero] at hcube
  have hzero : Tendsto (fun r => densityGaussMass Λ u c r / r ^ (3 + 2 * ℓ)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hcube.norm
    have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
    filter_upwards [hmem] with r hr
    have hr0 : 0 < r := hr.1
    have hpow : 1 ≤ r ^ (2 * ℓ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr.2.le (by linarith)
    have hsplit : r ^ (3 + 2 * ℓ) = r ^ 3 * r ^ (2 * ℓ) := by
      rw [Real.rpow_add hr0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hsplit, norm_div, norm_div, norm_mul, Real.norm_of_nonneg (pow_pos hr0 3).le,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hr0 _).le]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hr0 3)
      (le_mul_of_one_le_right (pow_pos hr0 3).le hpow)
  have h := tendsto_nhds_unique hlim hzero
  linarith

/-- **The integer degree.** With `ℓ = m` a natural number, a positive
limit of `M(r)/r^{3+2m}` at a zero of the density gives `1 ≤ m`. -/
theorem one_le_degree_of_zero (u : Cell → ℝ) (hu : Continuous u) (c : Phys)
    (hz : u (greenProjection Λ c) = 0) (m : ℕ) {A₀ : ℝ} (hA : 0 < A₀)
    (hlim : Tendsto (fun r => densityGaussMass Λ u c r / r ^ (3 + 2 * (m : ℝ))) (𝓝[>] 0)
      (𝓝 A₀)) : 1 ≤ m := by
  have hpos : (0 : ℝ) < m := degree_pos_of_zero u hu c hz m A₀ hA hlim
  exact_mod_cast hpos

end ThermalCrystals.Ground
