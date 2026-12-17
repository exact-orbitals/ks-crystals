import ThermalCrystals.Ground.TheoremJRows34
import ThermalCrystals.Ground.PhysicalConormalLinearModes

/-!
# Theorem J: `Π₁` on degree-zero and degree-one functions of `y`

* the degree-zero partial wave is a function of `‖y‖` alone (even in `y`);
* every coordinate `y_j` is a combination of the three degree-one harmonics `Y_{1,i}`;
* `Π₁` fixes `φ(‖y‖)·(w·y)` exactly (`partialWave_one_radial_dipole`);
* `Π₁` keeps `O(‖y‖^p)` bounds at the origin (`partialWave_one_isBigO`).
These feed the u-term (row 6) of Theorem J.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology Asymptotics
namespace ThermalCrystals.Ground

/-! ## Degree zero -/

theorem theoremJ_Y00_const (x : Phys) : Yk ⟨0, 0⟩ x = Yk ⟨0, 0⟩ 0 := by
  simpa using (sphHarm_smul 0 0 0 x).symm

theorem theoremJ_Y00_ne_zero : Yk ⟨0, 0⟩ (0 : Phys) ≠ 0 := by
  intro hc
  have orth := integral_Yk_mul ⟨0, 0⟩ ⟨0, 0⟩
  have h0 (w : sphere (0 : Phys) 1) : Yk ⟨0, 0⟩ (w : Phys) = 0 := (theoremJ_Y00_const _).trans hc
  simp [h0] at orth

theorem partialWave_zero_eq (ψ : Phys → ℂ) (y : Phys) :
    partialWave 0 ψ y = Yk ⟨0, 0⟩ 0 • angCoeff ⟨0, 0⟩ ψ ‖y‖ := by
  show ∑ i : Fin 1, _ = _
  rw [Fin.sum_univ_one, theoremJ_Y00_const]

theorem partialWave_zero_neg (ψ : Phys → ℂ) (y : Phys) :
    partialWave 0 ψ (-y) = partialWave 0 ψ y := by
  rw [partialWave_zero_eq, partialWave_zero_eq, norm_neg]

/-! ## Coordinates in the degree-one harmonic basis -/

theorem theoremJ_Y1_zero (i : Fin 3) : Yk ⟨1, i⟩ (0 : Phys) = 0 := by
  have := sphHarm_smul 1 i 0 (0 : Phys)
  simpa using this

theorem theoremJ_Y1_smul (i : Fin 3) (c : ℝ) (x : Phys) : Yk ⟨1, i⟩ (c • x) = c * Yk ⟨1, i⟩ x := by
  have := sphHarm_smul 1 i c x
  simpa using this

/-- Every coordinate is a fixed combination of the three degree-one harmonics. -/
theorem theoremJ_coord_Y1 (j : Fin 3) : ∃ c : Fin 3 → ℝ, ∀ x : Phys,
    x j = ∑ i : Fin 3, c i * Yk ⟨1, i⟩ x := by
  obtain ⟨c, hc⟩ := ColumnEngine.coordinate_mode_expansion_zero 0 j
  have hc0 := theoremJ_Y00_ne_zero
  refine ⟨fun i => c i / Yk ⟨0, 0⟩ (0 : Phys), ?_⟩
  -- on the sphere, a.e. and then everywhere by continuity
  have hae : (fun w : sphere (0 : Phys) 1 => (w : Phys) j) =ᵐ[sphMeasure]
      fun w => ∑ i : Fin 3, c i / Yk ⟨0, 0⟩ (0 : Phys) * Yk ⟨1, i⟩ w := by
    filter_upwards [hc] with w hw
    rw [theoremJ_Y00_const] at hw
    have : (w : Phys) j = (∑ i : Fin 3, c i * Yk ⟨1, i⟩ w) / Yk ⟨0, 0⟩ (0 : Phys) := by
      rw [← hw, mul_div_assoc, div_self hc0, mul_one]
    rw [this, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hcont1 : Continuous fun w : sphere (0 : Phys) 1 => (w : Phys) j := by fun_prop
  have hcont2 : Continuous fun w : sphere (0 : Phys) 1 => ∑ i : Fin 3, c i / Yk ⟨0, 0⟩ (0 : Phys) * Yk ⟨1, i⟩ w := by
    refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
    exact (continuous_Yk _).comp continuous_subtype_val
  have hsph := (Continuous.ae_eq_iff_eq sphMeasure hcont1 hcont2).mp hae
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · simp [theoremJ_Y1_zero]
  · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hω : ‖x‖⁻¹ • x ∈ sphere (0 : Phys) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
    have h1 := congrFun hsph ⟨_, hω⟩
    simp only at h1
    have hx' : x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    conv_lhs => rw [hx']
    conv_rhs => rw [hx']
    simp only [PiLp.smul_apply, smul_eq_mul, theoremJ_Y1_smul, h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

/-- A complex linear form `w·y` in the degree-one harmonic basis. -/
theorem theoremJ_dipole_Y1 (w : Fin 3 → ℂ) : ∃ d : Fin 3 → ℂ, ∀ x : Phys,
    cornerParent_dipole w x = ∑ i : Fin 3, (Yk ⟨1, i⟩ x : ℂ) * d i := by
  choose c hc using theoremJ_coord_Y1
  refine ⟨fun i => ∑ j : Fin 3, (c j i : ℂ) * w j, fun x => ?_⟩
  rw [cornerParent_dipole_apply]
  simp_rw [hc, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul, Complex.ofReal_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-! ## `Π₁` fixes radial multiples of linear forms -/

theorem theoremJ_sphere_continuous_integrable {f : sphere (0 : Phys) 1 → ℂ} (hf : Continuous f) :
    Integrable f sphMeasure := by
  have : CompactSpace (sphere (0 : Phys) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

/-- `Π₁ [φ(‖y‖) (w·y)] = φ(‖y‖) (w·y)`. -/
theorem partialWave_one_radial_dipole (φ : ℝ → ℂ) (w : Fin 3 → ℂ) (x : Phys) :
    partialWave 1 (fun y => φ ‖y‖ * cornerParent_dipole w y) x = φ ‖x‖ * cornerParent_dipole w x := by
  obtain ⟨d, hd⟩ := theoremJ_dipole_Y1 w
  rcases eq_or_ne x 0 with rfl | hx
  · simp [partialWave, theoremJ_Y1_zero]
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcoef (i : Fin 3) : angCoeff ⟨1, i⟩ (fun y => φ ‖y‖ * cornerParent_dipole w y) ‖x‖ =
      (φ ‖x‖ * ‖x‖) * d i := by
    unfold angCoeff
    have hpt (ω : sphere (0 : Phys) 1) : Yk ⟨1, i⟩ ω • (φ ‖‖x‖ • (ω : Phys)‖ *
        cornerParent_dipole w (‖x‖ • (ω : Phys))) =
        ∑ l : Fin 3, ((φ ‖x‖ * ‖x‖ * d l) * ((Yk ⟨1, i⟩ ω * Yk ⟨1, l⟩ ω : ℝ) : ℂ)) := by
      rw [norm_smul, norm_norm, norm_eq_of_mem_sphere ω, mul_one, hd, Complex.real_smul,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [theoremJ_Y1_smul]; push_cast; ring
    simp_rw [hpt]
    rw [integral_finsetSum _ fun l _ => ?_]
    · simp_rw [integral_const_mul, integral_complex_ofReal, integral_Yk_mul]
      rw [Finset.sum_eq_single i (fun l _ hl => by
        have : (⟨1, i⟩ : SphIdx) ≠ ⟨1, l⟩ := by
          intro h; rw [Sigma.mk.inj_iff] at h; exact hl (eq_of_heq h.2).symm
        simp [this]) (by simp)]
      simp
    · refine (theoremJ_sphere_continuous_integrable ?_)
      refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
      exact (((continuous_Yk _).comp continuous_subtype_val).mul
        ((continuous_Yk _).comp continuous_subtype_val))
  unfold partialWave
  simp_rw [hcoef]
  rw [hd x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx' : Yk ⟨1, i⟩ x = ‖x‖ * Yk ⟨1, i⟩ (‖x‖⁻¹ • x) := by
    rw [theoremJ_Y1_smul, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  rw [hx', Complex.real_smul]; push_cast; ring

/-! ## `Π₁` keeps power bounds at the origin -/

theorem partialWave_one_eventually_le {f : Phys → ℂ} {G : ℝ → ℝ}
    (h : ∀ᶠ y in 𝓝 (0 : Phys), ‖f y‖ ≤ G ‖y‖) :
    ∀ᶠ y in 𝓝 (0 : Phys), ‖partialWave 1 f y‖ ≤ pi1Const * G ‖y‖ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp h
  refine Filter.mem_of_superset (ball_mem_nhds 0 hδ) fun y hy => ?_
  refine partialWave_one_norm_le f y fun ω => ?_
  have hn : ‖‖y‖ • (ω : Phys)‖ = ‖y‖ := by
    rw [norm_smul, norm_norm, norm_eq_of_mem_sphere ω, mul_one]
  have hmem : ‖y‖ • (ω : Phys) ∈ ball (0 : Phys) δ := by
    rw [mem_ball_zero_iff, hn]; exact mem_ball_zero_iff.mp hy
  have h' : ‖f (‖y‖ • (ω : Phys))‖ ≤ G ‖‖y‖ • (ω : Phys)‖ := hball hmem
  rwa [hn] at h'

theorem partialWave_one_isBigO {f : Phys → ℂ} {p : ℝ}
    (h : f =O[𝓝 0] fun y => ‖y‖ ^ p) : partialWave 1 f =O[𝓝 0] fun y => ‖y‖ ^ p := by
  obtain ⟨C, hC⟩ := h.bound
  refine Asymptotics.IsBigO.of_bound (pi1Const * C) ?_
  have h' : ∀ᶠ y in 𝓝 (0 : Phys), ‖f y‖ ≤ C * ‖(‖y‖ ^ p)‖ := hC
  filter_upwards [partialWave_one_eventually_le (G := fun t => C * ‖t ^ p‖) h'] with y hy
  rw [mul_assoc]; exact hy

end ThermalCrystals.Ground
