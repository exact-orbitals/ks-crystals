import ThermalCrystals.NewtonShellLaw

/-!
# Smear kernel of a radial annular density

For a radial probability density `η` on `ℝ³` supported in the annulus `ρ₁ ≤ ‖y‖ ≤ ρ₂`, the
smear kernel is `K_η(y) = 1/‖y‖ - ∫ η(z)/‖y - z‖ dz`: the Coulomb potential of a unit point
charge minus the potential of the same charge smeared by `η`.

Main statements, for `h : AnnularSmear η ρ₁ ρ₂`:

* `smear_potential_eq`: Newton's theorem, `∫ η(z)/‖y - z‖ dz = ∫ η(z)/max ‖y‖ ‖z‖ dz` for `y ≠ 0`.
* `smearKernel_nonneg`: `0 ≤ K_η(y)` for `y ≠ 0`.
* `smearKernel_eq_zero`: `K_η(y) = 0` for `ρ₂ ≤ ‖y‖`.
* `smearKernel_inner`: `K_η(y) = 1/‖y‖ - c_η` for `0 < ‖y‖ ≤ ρ₁`, with `c_η = ∫ η(z)/‖z‖ dz`.

Route. Newton's theorem (`NewtonShell.integral_newton_shell`) and `∫ η = 1` give, for `y ≠ 0`,
`K_η(y) = ∫ η(z) (1/‖y‖ - 1/max ‖y‖ ‖z‖) dz` with a nonnegative integrand. The integrand is
dominated on `ℝ³ × ℝ³` by `1_{‖y‖ < ρ₂} / ‖y‖ · η(z)`, so Fubini applies. For `t > 0` the radial
integral `∫ (1/‖y‖ - 1/max ‖y‖ t) dy` equals `4π ∫₀ᵗ (s - s²/t) ds = (2π/3) t²`.

Boundary cases. The spheres `‖y‖ = ρ₁` and `‖y‖ = ρ₂` are covered by `smearKernel_inner` and
`smearKernel_eq_zero`. At `y = 0` the convention `1 / 0 = 0` gives `K_η(0) = -c_η < 0`, so
`smearKernel_nonneg` needs `y ≠ 0`. The identities `smear_potential_eq` and `smearKernel_inner`
are stated for `y ≠ 0`; they also hold at `y = 0`, where both sides reduce to the same
expression. An `AnnularSmear η ρ₁ ρ₂` exists only when `ρ₁ < ρ₂`, because a sphere is a null set.
The field `bdd` is not used in this file.
-/

open MeasureTheory Set Metric

noncomputable section

namespace ThermalCrystals.Ground

/-- A radial annular smearing density on `ℝ³`: a measurable, nonnegative, bounded, radial
function of unit mass that vanishes outside the annulus `ρ₁ ≤ ‖y‖ ≤ ρ₂`, where `0 < ρ₁ ≤ ρ₂`. -/
structure AnnularSmear (η : Phys → ℝ) (ρ₁ ρ₂ : ℝ) : Prop where
  pos : 0 < ρ₁
  le : ρ₁ ≤ ρ₂
  meas : Measurable η
  nonneg : ∀ y, 0 ≤ η y
  bdd : ∃ B, ∀ y, η y ≤ B
  radial : ∀ x y, ‖x‖ = ‖y‖ → η x = η y
  support : ∀ y, η y ≠ 0 → ρ₁ ≤ ‖y‖ ∧ ‖y‖ ≤ ρ₂
  mass : ∫ y, η y = 1

/-- The smear kernel `K_η(y) = 1/‖y‖ - ∫ η(z)/‖y - z‖ dz`. -/
def smearKernel (η : Phys → ℝ) (y : Phys) : ℝ := 1 / ‖y‖ - ∫ z, η z / ‖y - z‖

/-- The inverse moment `c_η = ∫ η(z)/‖z‖ dz`. -/
def smearInvMoment (η : Phys → ℝ) : ℝ := ∫ z, η z / ‖z‖

/-- The second moment `m₂(η) = ∫ ‖z‖² η(z) dz`. -/
def smearSecondMoment (η : Phys → ℝ) : ℝ := ∫ z, ‖z‖ ^ 2 * η z

variable {η : Phys → ℝ} {ρ₁ ρ₂ : ℝ}

/-- A density of unit mass is integrable. -/
private theorem smear_integrable (h : AnnularSmear η ρ₁ ρ₂) : Integrable η := by
  by_contra hni
  have hmass := h.mass
  rw [integral_undef hni] at hmass
  exact zero_ne_one hmass

/-- The shell integrand `η(z)/max ‖y‖ ‖z‖` is integrable for `y ≠ 0`. -/
private theorem integrable_smear_div_max (h : AnnularSmear η ρ₁ ρ₂) {y : Phys} (hy : y ≠ 0) :
    Integrable (fun z => η z / max ‖y‖ ‖z‖) := by
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
  refine ((smear_integrable h).div_const ‖y‖).mono'
    (h.meas.div (measurable_const.max measurable_norm)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (h.nonneg z) (hy'.le.trans (le_max_left _ _)))]
  exact div_le_div_of_nonneg_left (h.nonneg z) hy' (le_max_left _ _)

/-- **Newton's theorem** for an annular smear: off the origin, the Coulomb potential of `η` is
the shell formula. -/
theorem smear_potential_eq (h : AnnularSmear η ρ₁ ρ₂) {y : Phys} (hy : y ≠ 0) :
    ∫ z, η z / ‖y - z‖ = ∫ z, η z / max ‖y‖ ‖z‖ :=
  NewtonShell.integral_newton_shell h.meas h.nonneg h.radial hy

/-- Off the origin, the smear kernel is the integral of `η(z) (1/‖y‖ - 1/max ‖y‖ ‖z‖)`. -/
private theorem smearKernel_eq_integral (h : AnnularSmear η ρ₁ ρ₂) {y : Phys} (hy : y ≠ 0) :
    smearKernel η y = ∫ z, η z * (1 / ‖y‖ - 1 / max ‖y‖ ‖z‖) :=
  calc smearKernel η y = (∫ z, η z / ‖y‖) - ∫ z, η z / max ‖y‖ ‖z‖ := by
        rw [smearKernel, smear_potential_eq h hy, integral_div, h.mass]
    _ = ∫ z, (η z / ‖y‖ - η z / max ‖y‖ ‖z‖) :=
        (integral_sub ((smear_integrable h).div_const _) (integrable_smear_div_max h hy)).symm
    _ = ∫ z, η z * (1 / ‖y‖ - 1 / max ‖y‖ ‖z‖) := by
        congr 1 with z
        ring

/-- The smear kernel is nonnegative off the origin. -/
theorem smearKernel_nonneg (h : AnnularSmear η ρ₁ ρ₂) {y : Phys} (hy : y ≠ 0) :
    0 ≤ smearKernel η y := by
  rw [smearKernel_eq_integral h hy]
  refine integral_nonneg fun z => mul_nonneg (h.nonneg z) (sub_nonneg.mpr ?_)
  exact one_div_le_one_div_of_le (norm_pos_iff.mpr hy) (le_max_left _ _)

/-- The smear kernel vanishes on and outside the outer sphere of the annulus. -/
theorem smearKernel_eq_zero (h : AnnularSmear η ρ₁ ρ₂) {y : Phys} (hy : ρ₂ ≤ ‖y‖) :
    smearKernel η y = 0 := by
  have hy0 : y ≠ 0 := norm_pos_iff.mp (h.pos.trans_le (h.le.trans hy))
  have hzero : (fun z => η z * (1 / ‖y‖ - 1 / max ‖y‖ ‖z‖)) = fun _ => 0 := by
    funext z
    by_cases hz : η z = 0
    · rw [hz, zero_mul]
    · rw [max_eq_left ((h.support z hz).2.trans hy), sub_self, mul_zero]
  rw [smearKernel_eq_integral h hy0, hzero, integral_zero]

/-- On and inside the inner sphere of the annulus, away from the origin, the smear kernel is
`1/‖y‖` minus the inverse moment of `η`. -/
theorem smearKernel_inner (h : AnnularSmear η ρ₁ ρ₂) {y : Phys} (hy0 : y ≠ 0) (hy : ‖y‖ ≤ ρ₁) :
    smearKernel η y = 1 / ‖y‖ - smearInvMoment η := by
  have hfun : (fun z => η z / max ‖y‖ ‖z‖) = fun z => η z / ‖z‖ := by
    funext z
    by_cases hz : η z = 0
    · rw [hz, zero_div, zero_div]
    · rw [max_eq_right (hy.trans (h.support z hz).1)]
  rw [smearKernel, smear_potential_eq h hy0, hfun, smearInvMoment]

/-- Almost every point of `ℝ³` is not the origin. -/
private theorem ae_ne_zero_phys : ∀ᵐ y : Phys, y ≠ 0 := by
  have h0 : (volume : Measure Phys) {0} = 0 := measure_singleton 0
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with y hy
  simpa using hy

/-- `1/‖y‖` is integrable on every ball of `ℝ³` centred at the origin. -/
private theorem integrableOn_inv_norm_ball (R : ℝ) :
    IntegrableOn (fun y : Phys => 1 / ‖y‖) (ball (0 : Phys) R) := by
  have hfin : Module.finrank ℝ Phys = 3 := by simp
  refine (integrableOn_fun_norm_addHaar (μ := (volume : Measure Phys))
    (f := fun s : ℝ => 1 / s)).mpr ?_
  rw [hfin]
  refine (continuous_id.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
    (fun s hs => ?_) measurableSet_Ioo
  have hs0 : s ≠ 0 := hs.1.ne'
  simp only [id, smul_eq_mul]
  field_simp

end ThermalCrystals.Ground
