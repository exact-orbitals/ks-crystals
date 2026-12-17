import ThermalCrystals.Ground.SmearKernel
import ThermalCrystals.GreenSmearing
import ThermalCrystals.NewtonShellLaw

/-!
# Dipole kernel of an annular smear

Euclidean kernel facts for the smear lemma (kernel part). For a radial annular smear `η`
the dipole kernel `D_η(x, w) = -x·w/|w|³ - ∫ η(y) (3 x·y/|y|²) / |w + y| dy` is computed in closed
form (dipole shell law), and the radial primitive `Θ = smearTheta η` is shown to be a smooth
radial probability whose kernel has derivative `D_η`.

Main statements:

* `integral_dipole_shell`: for `AnnularSmear η ρ₁ ρ₂` and `w ≠ 0`,
  `∫ η(y) (3 x·y/|y|²) / |w + y| dy = -(x·w) ∫ η(y)/max(|w|,|y|)³ dy`.
* `exists_smoothAnnularSmear`: a smooth radial annular smear exists for `0 < ρ₁ < ρ₂`.
* `greenSmear_smearTheta` (T1): `GreenSmear ρ₂ Θ` for a smooth annular smear.
* `hasFDerivAt_smearTheta` (T2): `∇Θ(y) = -3 η(y) y/|y|²` at every `y`.
* `smearKernel_smearTheta_fderiv` (T3): for `w ≠ 0`, the kernel `K_Θ` is differentiable at `w`
  with derivative `x ↦ D_η(x, w)` (explicit form: `hasFDerivAt_smearKernel_smearTheta`).
* `smearKernel_smearTheta_eq_zero`: `K_Θ = 0` for `ρ₂ ≤ |w|`.

Route. The dipole shell law splits `x = (x·w/|w|²) w + u` with `u ⊥ w`. The `u` part vanishes by
the reflection in the plane orthogonal to `u`. The `w` part uses `2 w·y = |w + y|² - |w|² - |y|²`,
the shell mean of the distance (`integral_shell_distance`) and Newton's theorem. For `Θ`, polar
coordinates give `Θ(y) = 3 ∫_{|y|}^{ρ₂} η̃(σ)/σ dσ` with `η̃` the radial profile; the integrand
vanishes near `0`, so `Θ` is smooth. Fubini gives the enclosed mass of `Θ`, and Newton's theorem
with `hasDerivAt_shell_potential` gives the gradient of `K_Θ`.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace ThermalCrystals.Ground

open private integrableOn_inv_norm_ball from
  ThermalCrystals.Ground.SmearKernel

/-! ## Definitions and short facts -/

/-- A smooth radial probability density supported in the annulus `ρ₁ ≤ ‖y‖ < ρ₂`, with
`0 < ρ₁ < ρ₂`: smooth, radial, nonnegative and of mass one (`GreenSmear ρ₂ η`), and annular
(`AnnularSmear η ρ₁ ρ₂`). This is the smear of (S2). -/
structure SmoothAnnularSmear (η : Phys → ℝ) (ρ₁ ρ₂ : ℝ) : Prop where
  green : GreenSmear ρ₂ η
  annular : AnnularSmear η ρ₁ ρ₂
  lt : ρ₁ < ρ₂

/-- The library's short kernel of a point charge is the smear kernel `K_η`. -/
theorem pointShort_eq_smearKernel (η : Phys → ℝ) : pointShort η = smearKernel η := by
  funext y
  unfold pointShort smearKernel greenBareCoulomb
  rw [MeasureTheory.convolution_def, one_div]
  congr 1
  rw [← integral_sub_left_eq_self (fun z => η z / ‖y - z‖) volume y]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp [div_eq_inv_mul]

/-- `c₃(η) = ∫ η(z)/|z|³ dz` (`c₃ = (4π/3) Θ₀`). -/
def smearInvCubeMoment (η : Phys → ℝ) : ℝ := ∫ z, η z / ‖z‖ ^ 3

/-- The radial primitive `Θ(y) = ∫_{|y|}^∞ 3 η̃(σ)/σ dσ`, written without the radial
profile: `Θ(y) = (3/4π) ∫_{|z| ≥ |y|} η(z)/|z|³ dz`. It is needed only inside the proof of
(S2); no statement below mentions it. -/
def smearTheta (η : Phys → ℝ) (y : Phys) : ℝ :=
  (3 / (4 * Real.pi)) * ∫ z in {z : Phys | ‖y‖ ≤ ‖z‖}, η z / ‖z‖ ^ 3

/-- The signed smear `p_x(y) = η(y) (1 + 3 x·y/|y|²)`. -/
def smearPacket (η : Phys → ℝ) (x y : Phys) : ℝ := η y * (1 + 3 * ⟪x, y⟫_ℝ / ‖y‖ ^ 2)

/-- `p_x ≥ η/2` for `6|x| ≤ ρ₁`. -/
theorem smearPacket_ge {η : Phys → ℝ} {ρ₁ ρ₂ : ℝ} (h : AnnularSmear η ρ₁ ρ₂) {x : Phys}
    (hx : 6 * ‖x‖ ≤ ρ₁) (y : Phys) : η y / 2 ≤ smearPacket η x y := by
  unfold smearPacket
  by_cases hy : η y = 0
  · simp [hy]
  · have hρ := (h.support y hy).1
    have hy0 : 0 < ‖y‖ := h.pos.trans_le hρ
    have hin : |⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
    have hxy : 6 * ‖x‖ * ‖y‖ ≤ ‖y‖ * ‖y‖ :=
      mul_le_mul_of_nonneg_right (hx.trans hρ) hy0.le
    have hb : -(‖y‖ ^ 2 / 6) ≤ ⟪x, y⟫_ℝ := by
      have := (abs_le.mp hin).1
      nlinarith
    have ht : -(1 / 2 : ℝ) ≤ 3 * ⟪x, y⟫_ℝ / ‖y‖ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith [h.nonneg y]

/-- The dipole kernel `D_η(x, w) = x·∇K_Θ(w)`, written without `Θ`:
`D_η(x, w) = -x·w/|w|³ - ∫ η(y) (3 x·y/|y|²) / |w + y| dy`.
The second term is `x·∇(Θ ∗ 1/|·|)(w)` because `∇Θ(y) = -3 η(y) y/|y|²`. -/
def smearDipole (η : Phys → ℝ) (x w : Phys) : ℝ :=
  -⟪x, w⟫_ℝ / ‖w‖ ^ 3 - ∫ y, η y * (3 * ⟪x, y⟫_ℝ / ‖y‖ ^ 2) / ‖w + y‖

/-- The pole of the receiver inequality (R′):
`1_{|w| < ρ} (1/|w| - x·w/|w|³)`, with `w` = tag minus spectator. -/
def dipolePole (ρ : ℝ) (x w : Phys) : ℝ :=
  if ‖w‖ < ρ then 1 / ‖w‖ - ⟪x, w⟫_ℝ / ‖w‖ ^ 3 else 0

/-! ## Integrability helpers -/

variable {η : Phys → ℝ} {ρ₁ ρ₂ : ℝ}

/-- An annular smear is integrable (it has mass one). -/
theorem AnnularSmear.integrable (h : AnnularSmear η ρ₁ ρ₂) : Integrable η := by
  by_contra hni
  have hmass := h.mass
  rw [integral_undef hni] at hmass
  exact zero_ne_one hmass

/-- `η · c` is integrable when `c` is measurable and bounded on the annulus. -/
private theorem integrable_smear_mul (h : AnnularSmear η ρ₁ ρ₂) {c : Phys → ℝ}
    (hc : AEStronglyMeasurable c volume) {K : ℝ}
    (hK : ∀ y, ρ₁ ≤ ‖y‖ → ‖y‖ ≤ ρ₂ → |c y| ≤ K) : Integrable (fun y => η y * c y) := by
  refine (h.integrable.mul_const K).mono' (h.meas.aestronglyMeasurable.mul hc)
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nonneg y), mul_comm (η y) K]
  by_cases hy : η y = 0
  · simp [hy]
  · rw [mul_comm K]
    exact mul_le_mul_of_nonneg_left (hK y (h.support y hy).1 (h.support y hy).2) (h.nonneg y)

/-- A bounded measurable function supported in a ball, divided by the distance `‖w + y‖`, is
integrable. -/
private theorem integrable_div_norm_add {g : Phys → ℝ} (hg : AEStronglyMeasurable g volume)
    {C R : ℝ} (hC : ∀ y, |g y| ≤ C) (hR : ∀ y, g y ≠ 0 → ‖y‖ ≤ R) (w : Phys) :
    Integrable (fun y => g y / ‖w + y‖) := by
  set F : Phys → ℝ := (ball (0 : Phys) (‖w‖ + R + 1)).indicator (fun y => 1 / ‖y‖)
  have hF : Integrable F :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_inv_norm_ball _)
  have hFw : Integrable (fun y => F (w + y)) := hF.comp_add_left w
  refine (hFw.bdd_mul (c := C) hg (Eventually.of_forall fun y => ?_)).congr
    (Eventually.of_forall fun y => ?_)
  · rw [Real.norm_eq_abs]
    exact hC y
  · by_cases hy : g y = 0
    · simp [hy]
    · have hlt : ‖w + y‖ < ‖w‖ + R + 1 := by
        have := norm_add_le w y
        have := hR y hy
        linarith
      simp only [F, indicator_of_mem (mem_ball_zero_iff.mpr hlt), div_eq_mul_inv, one_mul]

/-- `η · c / ‖w + y‖` is integrable when `c` is measurable and bounded on the annulus. -/
private theorem integrable_smear_mul_div (h : AnnularSmear η ρ₁ ρ₂) {c : Phys → ℝ}
    (hc : AEStronglyMeasurable c volume) {K : ℝ}
    (hK : ∀ y, ρ₁ ≤ ‖y‖ → ‖y‖ ≤ ρ₂ → |c y| ≤ K) (w : Phys) :
    Integrable (fun y => η y * c y / ‖w + y‖) := by
  obtain ⟨B, hB⟩ := h.bdd
  refine integrable_div_norm_add (g := fun y => η y * c y) (h.meas.aestronglyMeasurable.mul hc)
    (C := |B| * |K|) (R := ρ₂) (fun y => ?_)
    (fun y hy => (h.support y (left_ne_zero_of_mul hy)).2) w
  rw [abs_mul, abs_of_nonneg (h.nonneg y)]
  by_cases hy : η y = 0
  · rw [hy, zero_mul]
    positivity
  · exact mul_le_mul ((hB y).trans (le_abs_self B))
      ((hK y (h.support y hy).1 (h.support y hy).2).trans (le_abs_self K)) (abs_nonneg _)
      (abs_nonneg B)

/-! ## Shell mean of the distance -/

private theorem sq_rpow_three_halves {a : ℝ} (ha : 0 ≤ a) : (a ^ 2) ^ (3 / 2 : ℝ) = a ^ 3 := by
  rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha, ← Real.rpow_natCast a 3]
  norm_num

/-- The distance from the axis point `s e₀` integrated along the axial chord of the sphere of
radius `r`. -/
private theorem integral_chord_distance {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    ∫ u in (-r)..r, Real.sqrt (s ^ 2 - 2 * s * u + r ^ 2) =
      2 * r * (max s r + min s r ^ 2 / (3 * max s r)) := by
  have hc : 2 * s ≠ 0 := by positivity
  have hfun : (fun u : ℝ => Real.sqrt (s ^ 2 - 2 * s * u + r ^ 2)) =
      fun u : ℝ => (fun v : ℝ => v ^ (1 / 2 : ℝ)) (s ^ 2 + r ^ 2 - 2 * s * u) := by
    funext u
    rw [Real.sqrt_eq_rpow]
    ring_nf
  rw [hfun, intervalIntegral.integral_comp_sub_mul (fun v : ℝ => v ^ (1 / 2 : ℝ)) hc
    (s ^ 2 + r ^ 2), integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 1 / 2))]
  rw [show s ^ 2 + r ^ 2 - 2 * s * r = |s - r| ^ 2 by rw [sq_abs]; ring,
    show s ^ 2 + r ^ 2 - 2 * s * -r = (s + r) ^ 2 by ring,
    show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, sq_rpow_three_halves (abs_nonneg _),
    sq_rpow_three_halves (by positivity : 0 ≤ s + r), smul_eq_mul]
  rcases le_total s r with hsr | hrs
  · rw [max_eq_right hsr, min_eq_left hsr, abs_of_nonpos (sub_nonpos.mpr hsr)]
    field_simp
    ring
  · rw [max_eq_left hrs, min_eq_right hrs, abs_of_nonneg (sub_nonneg.mpr hrs)]
    field_simp
    ring

private theorem lintegral_chord_distance {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    (∫⁻ u in Ioo (-r) r, ENNReal.ofReal (Real.sqrt (s ^ 2 - 2 * s * u + r ^ 2))) =
      ENNReal.ofReal (2 * r * (max s r + min s r ^ 2 / (3 * max s r))) := by
  have hcont : Continuous fun u : ℝ => Real.sqrt (s ^ 2 - 2 * s * u + r ^ 2) := by fun_prop
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← integral_chord_distance hs hr,
    intervalIntegral.integral_of_le (by linarith),
    ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
        (hcont.intervalIntegrable _ _))
      (Eventually.of_forall fun u => Real.sqrt_nonneg _)]

/-- The distance law on the axis, as an identity of Lebesgue integrals. -/
private theorem lintegral_distance_axis {g : ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ r, 0 ≤ g r)
    {s : ℝ} (hs : 0 < s) :
    (∫⁻ y : Phys, ENNReal.ofReal (g ‖y‖ * Real.sqrt (s ^ 2 - 2 * s * y 0 + ‖y‖ ^ 2))) =
      ∫⁻ y : Phys,
        ENNReal.ofReal (g ‖y‖ * (max s ‖y‖ + min s ‖y‖ ^ 2 / (3 * max s ‖y‖))) := by
  have h1 := NewtonShell.lintegral_axis_radius
    (fun p => ENNReal.ofReal (g p.2 * Real.sqrt (s ^ 2 - 2 * s * p.1 + p.2 ^ 2)))
    (by fun_prop)
  have h2 := NewtonShell.lintegral_axis_radius
    (fun p => ENNReal.ofReal (g p.2 * (max s p.2 + min s p.2 ^ 2 / (3 * max s p.2))))
    (by fun_prop)
  simp only at h1 h2
  rw [h1, h2]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr : 0 < r := hr
  have hM : 0 < max s r := lt_max_of_lt_left hs
  have hc : 0 ≤ max s r + min s r ^ 2 / (3 * max s r) := by positivity
  have hL : (∫⁻ u in Ioo (-r) r,
      ENNReal.ofReal r * ENNReal.ofReal (g r * Real.sqrt (s ^ 2 - 2 * s * u + r ^ 2))) =
      ENNReal.ofReal (r * g r) *
        ENNReal.ofReal (2 * r * (max s r + min s r ^ 2 / (3 * max s r))) := by
    rw [← lintegral_chord_distance hs hr, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun u => ?_
    rw [ENNReal.ofReal_mul (hg0 r), ENNReal.ofReal_mul hr.le]
    ring
  have hR : (∫⁻ _ in Ioo (-r) r,
      ENNReal.ofReal r * ENNReal.ofReal (g r * (max s r + min s r ^ 2 / (3 * max s r)))) =
      ENNReal.ofReal (r * g r) *
        ENNReal.ofReal (2 * r * (max s r + min s r ^ 2 / (3 * max s r))) := by
    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Ioo, ← ENNReal.ofReal_mul hr.le,
      ← ENNReal.ofReal_mul (mul_nonneg hr.le (mul_nonneg (hg0 r) hc)),
      ← ENNReal.ofReal_mul (mul_nonneg hr.le (hg0 r))]
    congr 1
    ring
  rw [hL, hR]

/-- **Shell mean of the distance.** For a nonnegative measurable radial density on `ℝ³` and
`x ≠ 0`, the integral of `ρ(y) ‖x - y‖` is the integral of
`ρ(y) (M + m²/(3M))` with `M = max ‖x‖ ‖y‖` and `m = min ‖x‖ ‖y‖`. -/
theorem integral_shell_distance {ρ : Phys → ℝ} (hmeas : Measurable ρ) (hnn : ∀ y, 0 ≤ ρ y)
    (hrad : ∀ x y, ‖x‖ = ‖y‖ → ρ x = ρ y) {x : Phys} (hx : x ≠ 0) :
    (∫ y, ρ y * ‖x - y‖) =
      ∫ y, ρ y * (max ‖x‖ ‖y‖ + min ‖x‖ ‖y‖ ^ 2 / (3 * max ‖x‖ ‖y‖)) := by
  set s := ‖x‖ with hs_def
  have hs : 0 < s := norm_pos_iff.mpr hx
  set e₀ : Phys := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  set g : ℝ → ℝ := fun r => ρ (r • e₀)
  have hg : Measurable g := hmeas.comp (measurable_id.smul_const e₀)
  have hρg : ∀ y, ρ y = g ‖y‖ := fun y =>
    hrad _ _ (by rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_norm])
  obtain ⟨R, hR⟩ := RealAnalysis.EqualNormIsometry.exists_linearIsometryEquiv_of_norm_eq
    (x := s • e₀) (y := x) (by rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_pos hs])
  have hrot : (∫ y, ρ y * ‖x - y‖) = ∫ y, ρ y * ‖s • e₀ - y‖ := by
    rw [← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding]
    congr 1 with y
    rw [← hR, ← map_sub, R.norm_map, hρg (R y), R.norm_map, ← hρg]
  rw [hrot]
  have hL : ∀ y : Phys, ρ y * ‖s • e₀ - y‖ =
      g ‖y‖ * Real.sqrt (s ^ 2 - 2 * s * y 0 + ‖y‖ ^ 2) := by
    intro y
    rw [NewtonShell.norm_axis_sub, hρg]
  have hRr : ∀ y : Phys, ρ y * (max s ‖y‖ + min s ‖y‖ ^ 2 / (3 * max s ‖y‖)) =
      g ‖y‖ * (max s ‖y‖ + min s ‖y‖ ^ 2 / (3 * max s ‖y‖)) := fun y => by rw [hρg]
  simp_rw [hL, hRr]
  rw [integral_eq_lintegral_of_nonneg_ae, integral_eq_lintegral_of_nonneg_ae,
    lintegral_distance_axis hg (fun r => hnn _) hs]
  · refine Eventually.of_forall fun y => mul_nonneg (hnn _) ?_
    have hM : 0 < max s ‖y‖ := lt_max_of_lt_left hs
    positivity
  · exact ((hg.comp measurable_norm).mul ((measurable_const.max measurable_norm).add
      (((measurable_const.min measurable_norm).pow_const 2).div
        (measurable_const.mul (measurable_const.max measurable_norm))))).aestronglyMeasurable
  · exact Eventually.of_forall fun y => mul_nonneg (hnn _) (Real.sqrt_nonneg _)
  · fun_prop

/-- The shell mean of the distance at `-w`: `∫ ρ(y) ‖w + y‖ dy` is the shell formula. -/
private theorem integral_shell_distance_add {ρ : Phys → ℝ} (hmeas : Measurable ρ)
    (hnn : ∀ y, 0 ≤ ρ y) (hrad : ∀ x y, ‖x‖ = ‖y‖ → ρ x = ρ y) {w : Phys} (hw : w ≠ 0) :
    (∫ y, ρ y * ‖w + y‖) =
      ∫ y, ρ y * (max ‖w‖ ‖y‖ + min ‖w‖ ‖y‖ ^ 2 / (3 * max ‖w‖ ‖y‖)) := by
  have hneg := integral_neg_eq_self (fun y : Phys => ρ y * ‖w - y‖) volume
  rw [← integral_shell_distance hmeas hnn hrad hw, ← hneg]
  congr 1 with y
  simp only [hrad (-y) y (norm_neg y), sub_neg_eq_add]

/-- Newton's theorem at `-w`: `∫ ρ(y)/‖w + y‖ dy = ∫ ρ(y)/max ‖w‖ ‖y‖ dy`. -/
private theorem integral_newton_shell_add {ρ : Phys → ℝ} (hmeas : Measurable ρ)
    (hnn : ∀ y, 0 ≤ ρ y) (hrad : ∀ x y, ‖x‖ = ‖y‖ → ρ x = ρ y) {w : Phys} (hw : w ≠ 0) :
    (∫ y, ρ y / ‖w + y‖) = ∫ y, ρ y / max ‖w‖ ‖y‖ := by
  have hneg := integral_neg_eq_self (fun y : Phys => ρ y / ‖w - y‖) volume
  rw [← NewtonShell.integral_newton_shell hmeas hnn hrad hw, ← hneg]
  congr 1 with y
  simp only [hrad (-y) y (norm_neg y), sub_neg_eq_add]

/-! ## The dipole shell law -/

/-- The integrand of the dipole kernel is integrable. -/
theorem integrable_dipole_integrand (h : AnnularSmear η ρ₁ ρ₂) (x w : Phys) :
    Integrable (fun y => η y * (3 * ⟪x, y⟫_ℝ / ‖y‖ ^ 2) / ‖w + y‖) := by
  refine integrable_smear_mul_div h (c := fun y => 3 * ⟪x, y⟫_ℝ / ‖y‖ ^ 2)
    (K := 3 * ‖x‖ / ρ₁) (Measurable.aestronglyMeasurable (by fun_prop))
    (fun y hy1 _ => ?_) w
  have hy0 : 0 < ‖y‖ := h.pos.trans_le hy1
  have hin := abs_real_inner_le_norm x y
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
    abs_of_pos (by positivity : 0 < ‖y‖ ^ 2), div_le_div_iff₀ (by positivity) h.pos]
  have h1 : |⟪x, y⟫_ℝ| * ρ₁ ≤ ‖x‖ * ‖y‖ * ρ₁ := mul_le_mul_of_nonneg_right hin h.pos.le
  have h2 : ‖x‖ * ‖y‖ * ρ₁ ≤ ‖x‖ * ‖y‖ * ‖y‖ :=
    mul_le_mul_of_nonneg_left hy1 (mul_nonneg (norm_nonneg _) hy0.le)
  nlinarith

/-- The dipole integral vanishes in a direction `u` orthogonal to `w`: reflect in the plane
orthogonal to `u`, which fixes `w` and `η` and reverses `u·y`. -/
private theorem dipole_integral_orth (h : AnnularSmear η ρ₁ ρ₂) {u w : Phys}
    (huw : ⟪u, w⟫_ℝ = 0) :
    ∫ y, η y * (3 * ⟪u, y⟫_ℝ / ‖y‖ ^ 2) / ‖w + y‖ = 0 := by
  set R : Phys ≃ₗᵢ[ℝ] Phys := (ℝ ∙ u)ᗮ.reflection
  have hRu : R u = -u := Submodule.reflection_orthogonalComplement_singleton_eq_neg u
  have hRw : R w = w := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr huw)
  have hinner : ∀ y, ⟪u, R y⟫_ℝ = -⟪u, y⟫_ℝ := by
    intro y
    calc ⟪u, R y⟫_ℝ = ⟪R u, R (R y)⟫_ℝ := (R.inner_map_map u (R y)).symm
      _ = -⟪u, y⟫_ℝ := by
        rw [Submodule.reflection_reflection, hRu, inner_neg_left]
  have hnorm : ∀ y, ‖w + R y‖ = ‖w + y‖ := by
    intro y
    conv_lhs => rw [← hRw]
    rw [← map_add, R.norm_map]
  have hcomp := R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
    (fun y => η y * (3 * ⟪u, y⟫_ℝ / ‖y‖ ^ 2) / ‖w + y‖)
  have hneg : (fun y => η (R y) * (3 * ⟪u, R y⟫_ℝ / ‖R y‖ ^ 2) / ‖w + R y‖) =
      fun y => -(η y * (3 * ⟪u, y⟫_ℝ / ‖y‖ ^ 2) / ‖w + y‖) := by
    funext y
    rw [h.radial (R y) y (R.norm_map y), hinner, R.norm_map, hnorm]
    ring
  change ∫ y, η (R y) * (3 * ⟪u, R y⟫_ℝ / ‖R y‖ ^ 2) / ‖w + R y‖ = _ at hcomp
  rw [hneg, integral_neg] at hcomp
  linarith

/-- The pointwise split behind the dipole integral in the direction `w`:
`2 w·y = ‖w + y‖² - ‖w‖² - ‖y‖²`. -/
private theorem dipole_self_split (w y : Phys) (a : ℝ) :
    a * (3 * ⟪w, y⟫_ℝ / ‖y‖ ^ 2) / ‖w + y‖ =
      3 / 2 * (a / ‖y‖ ^ 2 * ‖w + y‖ - a * (‖w‖ ^ 2 + ‖y‖ ^ 2) / ‖y‖ ^ 2 / ‖w + y‖) := by
  by_cases hy : y = 0
  · simp [hy]
  by_cases hwy : w + y = 0
  · simp [hwy]
  have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hwy' : ‖w + y‖ ≠ 0 := norm_ne_zero_iff.mpr hwy
  have hsq := norm_add_sq_real w y
  field_simp
  linear_combination (-a) * hsq

/-- The shell value of the dipole integral in the direction `w`. -/
private theorem dipole_shell_pointwise (h : AnnularSmear η ρ₁ ρ₂) {w : Phys} (hw : w ≠ 0)
    (y : Phys) :
    3 / 2 * (η y / ‖y‖ ^ 2 * (max ‖w‖ ‖y‖ + min ‖w‖ ‖y‖ ^ 2 / (3 * max ‖w‖ ‖y‖)) -
        η y * (‖w‖ ^ 2 + ‖y‖ ^ 2) / ‖y‖ ^ 2 / max ‖w‖ ‖y‖) =
      -‖w‖ ^ 2 * (η y / max ‖w‖ ‖y‖ ^ 3) := by
  by_cases hy : η y = 0
  · simp [hy]
  have hr : 0 < ‖y‖ := h.pos.trans_le (h.support y hy).1
  have hs : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rcases le_total ‖y‖ ‖w‖ with hle | hle
  · rw [max_eq_left hle, min_eq_right hle]
    field_simp
    ring
  · rw [max_eq_right hle, min_eq_left hle]
    field_simp
    ring

/-- The dipole integral in the direction `w`, by the shell mean of the distance and Newton's
theorem. -/
private theorem dipole_integral_self (h : AnnularSmear η ρ₁ ρ₂) {w : Phys} (hw : w ≠ 0) :
    ∫ y, η y * (3 * ⟪w, y⟫_ℝ / ‖y‖ ^ 2) / ‖w + y‖ =
      -‖w‖ ^ 2 * ∫ y, η y / max ‖w‖ ‖y‖ ^ 3 := by
  have hs : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set ρa : Phys → ℝ := fun y => η y / ‖y‖ ^ 2 with hρa
  set ρb : Phys → ℝ := fun y => η y * (‖w‖ ^ 2 + ‖y‖ ^ 2) / ‖y‖ ^ 2 with hρb
  have hρa_meas : Measurable ρa := h.meas.div (measurable_norm.pow_const 2)
  have hρb_meas : Measurable ρb :=
    (h.meas.mul (measurable_const.add (measurable_norm.pow_const 2))).div
      (measurable_norm.pow_const 2)
  have hρa_nn : ∀ y, 0 ≤ ρa y := fun y => div_nonneg (h.nonneg y) (by positivity)
  have hρb_nn : ∀ y, 0 ≤ ρb y := fun y =>
    div_nonneg (mul_nonneg (h.nonneg y) (by positivity)) (by positivity)
  have hρa_rad : ∀ x y, ‖x‖ = ‖y‖ → ρa x = ρa y := fun x y hxy => by
    simp only [ρa, h.radial x y hxy, hxy]
  have hρb_rad : ∀ x y, ‖x‖ = ‖y‖ → ρb x = ρb y := fun x y hxy => by
    simp only [ρb, h.radial x y hxy, hxy]
  -- integrability of the four pieces
  have hia : Integrable (fun y => ρa y * ‖w + y‖) := by
    refine (integrable_smear_mul h (c := fun y => ‖w + y‖ / ‖y‖ ^ 2)
      (K := (‖w‖ + ρ₂) / ρ₁ ^ 2) (Measurable.aestronglyMeasurable (by fun_prop))
      (fun y hy1 hy2 => ?_)).congr
      (Eventually.of_forall fun y => ?_)
    · have hy0 : 0 < ‖y‖ := h.pos.trans_le hy1
      rw [abs_of_nonneg (by positivity)]
      have hn : ‖w + y‖ ≤ ‖w‖ + ρ₂ := (norm_add_le w y).trans (by linarith)
      exact div_le_div₀ ((norm_nonneg _).trans hn) hn (pow_pos h.pos 2)
        (pow_le_pow_left₀ h.pos.le hy1 2)
    · simp only [ρa]
      ring
  have hib : Integrable (fun y => ρb y / ‖w + y‖) := by
    refine (integrable_smear_mul_div h (c := fun y => (‖w‖ ^ 2 + ‖y‖ ^ 2) / ‖y‖ ^ 2)
      (K := (‖w‖ ^ 2 + ρ₂ ^ 2) / ρ₁ ^ 2) (Measurable.aestronglyMeasurable (by fun_prop))
      (fun y hy1 hy2 => ?_) w).congr
      (Eventually.of_forall fun y => ?_)
    · have hy0 : 0 < ‖y‖ := h.pos.trans_le hy1
      rw [abs_of_nonneg (by positivity)]
      have hnum : ‖w‖ ^ 2 + ‖y‖ ^ 2 ≤ ‖w‖ ^ 2 + ρ₂ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg y) hy2 2
        linarith
      exact div_le_div₀ (by positivity) hnum (pow_pos h.pos 2)
        (pow_le_pow_left₀ h.pos.le hy1 2)
    · simp only [ρb]
      ring
  have hia' : Integrable (fun y =>
      ρa y * (max ‖w‖ ‖y‖ + min ‖w‖ ‖y‖ ^ 2 / (3 * max ‖w‖ ‖y‖))) := by
    refine (integrable_smear_mul h (c := fun y =>
      (max ‖w‖ ‖y‖ + min ‖w‖ ‖y‖ ^ 2 / (3 * max ‖w‖ ‖y‖)) / ‖y‖ ^ 2)
      (K := 2 * (‖w‖ + ρ₂) / ρ₁ ^ 2) (Measurable.aestronglyMeasurable (by fun_prop))
      (fun y hy1 hy2 => ?_)).congr
      (Eventually.of_forall fun y => ?_)
    · have hy0 : 0 < ‖y‖ := h.pos.trans_le hy1
      have hM : 0 < max ‖w‖ ‖y‖ := lt_max_of_lt_left hs
      have hMle : max ‖w‖ ‖y‖ ≤ ‖w‖ + ρ₂ := max_le (by linarith) (by linarith)
      have hm0 : 0 ≤ min ‖w‖ ‖y‖ := le_min hs.le hy0.le
      have hmM : min ‖w‖ ‖y‖ ≤ max ‖w‖ ‖y‖ := min_le_max
      have hq : min ‖w‖ ‖y‖ ^ 2 / (3 * max ‖w‖ ‖y‖) ≤ max ‖w‖ ‖y‖ := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      rw [abs_of_nonneg (by positivity)]
      exact div_le_div₀ (by linarith) (by linarith) (pow_pos h.pos 2)
        (pow_le_pow_left₀ h.pos.le hy1 2)
    · simp only [ρa]
      ring
  have hib' : Integrable (fun y => ρb y / max ‖w‖ ‖y‖) := by
    refine (integrable_smear_mul h (c := fun y =>
      (‖w‖ ^ 2 + ‖y‖ ^ 2) / ‖y‖ ^ 2 / max ‖w‖ ‖y‖)
      (K := (‖w‖ ^ 2 + ρ₂ ^ 2) / ρ₁ ^ 2 / ‖w‖) (Measurable.aestronglyMeasurable (by fun_prop))
      (fun y hy1 hy2 => ?_)).congr
      (Eventually.of_forall fun y => ?_)
    · have hy0 : 0 < ‖y‖ := h.pos.trans_le hy1
      have hM : 0 < max ‖w‖ ‖y‖ := lt_max_of_lt_left hs
      rw [abs_of_nonneg (by positivity)]
      have hnum : ‖w‖ ^ 2 + ‖y‖ ^ 2 ≤ ‖w‖ ^ 2 + ρ₂ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg y) hy2 2
        linarith
      exact div_le_div₀ (by positivity) (div_le_div₀ (by positivity) hnum (pow_pos h.pos 2)
        (pow_le_pow_left₀ h.pos.le hy1 2)) hs (le_max_left _ _)
    · simp only [ρb]
      ring
  have hA := integral_shell_distance_add hρa_meas hρa_nn hρa_rad hw
  have hB := integral_newton_shell_add hρb_meas hρb_nn hρb_rad hw
  calc ∫ y, η y * (3 * ⟪w, y⟫_ℝ / ‖y‖ ^ 2) / ‖w + y‖
      = ∫ y, 3 / 2 * (ρa y * ‖w + y‖ - ρb y / ‖w + y‖) := by
        congr 1 with y
        exact dipole_self_split w y (η y)
    _ = 3 / 2 * ((∫ y, ρa y * ‖w + y‖) - ∫ y, ρb y / ‖w + y‖) := by
        rw [integral_const_mul, integral_sub hia hib]
    _ = 3 / 2 * ((∫ y, ρa y * (max ‖w‖ ‖y‖ + min ‖w‖ ‖y‖ ^ 2 / (3 * max ‖w‖ ‖y‖))) -
          ∫ y, ρb y / max ‖w‖ ‖y‖) := by rw [hA, hB]
    _ = ∫ y, 3 / 2 * (ρa y * (max ‖w‖ ‖y‖ + min ‖w‖ ‖y‖ ^ 2 / (3 * max ‖w‖ ‖y‖)) -
          ρb y / max ‖w‖ ‖y‖) := by rw [integral_const_mul, integral_sub hia' hib']
    _ = ∫ y, -‖w‖ ^ 2 * (η y / max ‖w‖ ‖y‖ ^ 3) := by
        congr 1 with y
        exact dipole_shell_pointwise h hw y
    _ = -‖w‖ ^ 2 * ∫ y, η y / max ‖w‖ ‖y‖ ^ 3 := integral_const_mul _ _

/-- **Dipole shell law.** For a radial annular smear and `w ≠ 0`,
`∫ η(y) (3 x·y/‖y‖²) / ‖w + y‖ dy = -(x·w) ∫ η(y)/max(‖w‖, ‖y‖)³ dy`. -/
theorem integral_dipole_shell (h : AnnularSmear η ρ₁ ρ₂) {w : Phys} (hw : w ≠ 0) (x : Phys) :
    ∫ y, η y * (3 * ⟪x, y⟫_ℝ / ‖y‖ ^ 2) / ‖w + y‖ =
      -⟪x, w⟫_ℝ * ∫ y, η y / max ‖w‖ ‖y‖ ^ 3 := by
  have hw2 : ‖w‖ ^ 2 ≠ 0 := by positivity
  set α : ℝ := ⟪x, w⟫_ℝ / ‖w‖ ^ 2 with hα
  set u : Phys := x - α • w with hu
  have huw : ⟪u, w⟫_ℝ = 0 := by
    rw [hu, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hα]
    field_simp
    ring
  have hxy : ∀ y, ⟪x, y⟫_ℝ = α * ⟪w, y⟫_ℝ + ⟪u, y⟫_ℝ := fun y => by
    rw [hu, inner_sub_left, real_inner_smul_left]
    ring
  have hfun : (fun y => η y * (3 * ⟪x, y⟫_ℝ / ‖y‖ ^ 2) / ‖w + y‖) = fun y =>
      α * (η y * (3 * ⟪w, y⟫_ℝ / ‖y‖ ^ 2) / ‖w + y‖) +
        η y * (3 * ⟪u, y⟫_ℝ / ‖y‖ ^ 2) / ‖w + y‖ := by
    funext y
    rw [hxy y]
    ring
  rw [hfun, integral_add ((integrable_dipole_integrand h w w).const_mul α)
    (integrable_dipole_integrand h u w), integral_const_mul, dipole_integral_self h hw,
    dipole_integral_orth h huw, hα]
  field_simp
  ring

/-- The dipole kernel in shell form: for `w ≠ 0`,
`D_η(x, w) = (-1/‖w‖³ + ∫ η(y)/max(‖w‖, ‖y‖)³ dy) (x·w)`. -/
theorem smearDipole_eq_shell (h : AnnularSmear η ρ₁ ρ₂) (x : Phys) {w : Phys} (hw : w ≠ 0) :
    smearDipole η x w = (-(1 / ‖w‖ ^ 3) + ∫ y, η y / max ‖w‖ ‖y‖ ^ 3) * ⟪x, w⟫_ℝ := by
  rw [smearDipole, integral_dipole_shell h hw x]
  ring

/-! ## The kernel facts of `smearDipole_statement` -/

/-- On and outside the outer sphere the shell integral is `1/‖w‖³`. -/
private theorem shell_cube_outer (h : AnnularSmear η ρ₁ ρ₂) {w : Phys} (hw : ρ₂ ≤ ‖w‖) :
    ∫ y, η y / max ‖w‖ ‖y‖ ^ 3 = 1 / ‖w‖ ^ 3 := by
  have hfun : (fun y => η y / max ‖w‖ ‖y‖ ^ 3) = fun y => η y / ‖w‖ ^ 3 := by
    funext y
    by_cases hy : η y = 0
    · simp [hy]
    · rw [max_eq_left ((h.support y hy).2.trans hw)]
  rw [hfun, integral_div, h.mass]

/-- On and inside the inner sphere the shell integral is `c₃`. -/
private theorem shell_cube_inner (h : AnnularSmear η ρ₁ ρ₂) {w : Phys} (hw : ‖w‖ ≤ ρ₁) :
    ∫ y, η y / max ‖w‖ ‖y‖ ^ 3 = smearInvCubeMoment η := by
  rw [smearInvCubeMoment]
  congr 1 with y
  by_cases hy : η y = 0
  · simp [hy]
  · rw [max_eq_right (hw.trans (h.support y hy).1)]

/-- The shell integral lies between `0` and `1/‖w‖³`. -/
private theorem shell_cube_bounds (h : AnnularSmear η ρ₁ ρ₂) {w : Phys} (hw : w ≠ 0) :
    0 ≤ ∫ y, η y / max ‖w‖ ‖y‖ ^ 3 ∧ ∫ y, η y / max ‖w‖ ‖y‖ ^ 3 ≤ 1 / ‖w‖ ^ 3 := by
  have hs : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hle : ∀ y, η y / max ‖w‖ ‖y‖ ^ 3 ≤ η y / ‖w‖ ^ 3 := fun y =>
    div_le_div_of_nonneg_left (h.nonneg y) (by positivity)
      (pow_le_pow_left₀ hs.le (le_max_left _ _) 3)
  have hnn : ∀ y, 0 ≤ η y / max ‖w‖ ‖y‖ ^ 3 := fun y =>
    div_nonneg (h.nonneg y) (pow_nonneg (hs.le.trans (le_max_left _ _)) 3)
  refine ⟨integral_nonneg hnn, ?_⟩
  have hint : Integrable (fun y => η y / max ‖w‖ ‖y‖ ^ 3) :=
    (h.integrable.div_const (‖w‖ ^ 3)).mono'
      (h.meas.div ((measurable_const.max measurable_norm).pow_const 3)).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn y)]
        exact hle y)
  calc ∫ y, η y / max ‖w‖ ‖y‖ ^ 3 ≤ ∫ y, η y / ‖w‖ ^ 3 :=
        integral_mono hint (h.integrable.div_const _) hle
    _ = 1 / ‖w‖ ^ 3 := by rw [integral_div, h.mass]

/-- The dipole kernel vanishes on and outside the outer sphere of the annulus. -/
theorem smearDipole_eq_zero (h : AnnularSmear η ρ₁ ρ₂) (x : Phys) {w : Phys}
    (hw : ρ₂ ≤ ‖w‖) : smearDipole η x w = 0 := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (h.pos.trans_le (h.le.trans hw))
  rw [smearDipole_eq_shell h x hw0, shell_cube_outer h hw]
  ring

/-- On and inside the inner sphere, away from the origin, the dipole kernel is
`-x·w/‖w‖³ + c₃ x·w`. -/
theorem smearDipole_inner (h : AnnularSmear η ρ₁ ρ₂) (x : Phys) {w : Phys} (hw0 : w ≠ 0)
    (hw : ‖w‖ ≤ ρ₁) :
    smearDipole η x w = -⟪x, w⟫_ℝ / ‖w‖ ^ 3 + smearInvCubeMoment η * ⟪x, w⟫_ℝ := by
  rw [smearDipole_eq_shell h x hw0, shell_cube_inner h hw]
  ring

/-- Off the origin the dipole kernel is bounded by `‖x‖/‖w‖²`. -/
theorem abs_smearDipole_le (h : AnnularSmear η ρ₁ ρ₂) (x : Phys) {w : Phys} (hw : w ≠ 0) :
    |smearDipole η x w| ≤ ‖x‖ / ‖w‖ ^ 2 := by
  have hs : 0 < ‖w‖ := norm_pos_iff.mpr hw
  obtain ⟨h0, h1⟩ := shell_cube_bounds h hw
  have hpos : 0 ≤ 1 / ‖w‖ ^ 3 := by positivity
  have hc : |-(1 / ‖w‖ ^ 3) + ∫ y, η y / max ‖w‖ ‖y‖ ^ 3| ≤ 1 / ‖w‖ ^ 3 := by
    rw [abs_le]
    constructor <;> linarith
  have hin : |⟪x, w⟫_ℝ| ≤ ‖x‖ * ‖w‖ := abs_real_inner_le_norm x w
  rw [smearDipole_eq_shell h x hw, abs_mul]
  calc _ ≤ 1 / ‖w‖ ^ 3 * (‖x‖ * ‖w‖) := mul_le_mul hc hin (abs_nonneg _) hpos
    _ = ‖x‖ / ‖w‖ ^ 2 := by
        field_simp

/-- The dipole kernel is odd in `w` (at `w = 0` it vanishes). -/
theorem smearDipole_neg (h : AnnularSmear η ρ₁ ρ₂) (x w : Phys) :
    smearDipole η x (-w) = -smearDipole η x w := by
  by_cases hw : w = 0
  · subst hw
    have hodd := integral_neg_eq_self
      (fun y : Phys => η y * (3 * ⟪x, y⟫_ℝ / ‖y‖ ^ 2) / ‖(0 : Phys) + y‖) volume
    have hfun : (fun y : Phys => η (-y) * (3 * ⟪x, -y⟫_ℝ / ‖-y‖ ^ 2) / ‖(0 : Phys) + -y‖) =
        fun y => -(η y * (3 * ⟪x, y⟫_ℝ / ‖y‖ ^ 2) / ‖(0 : Phys) + y‖) := by
      funext y
      rw [h.radial (-y) y (norm_neg y), inner_neg_right, norm_neg, zero_add, zero_add,
        norm_neg]
      ring
    simp only [hfun, integral_neg] at hodd
    have h0 : ∫ y, η y * (3 * ⟪x, y⟫_ℝ / ‖y‖ ^ 2) / ‖(0 : Phys) + y‖ = 0 := by linarith
    simp only [smearDipole, neg_zero, norm_zero, inner_zero_right, h0]
    ring
  · rw [smearDipole_eq_shell h x (neg_ne_zero.mpr hw), smearDipole_eq_shell h x hw, norm_neg,
      inner_neg_right]
    ring

/-! ## Existence of a smooth annular smear -/

/-- **Existence of the smear** (`exists_smoothAnnularSmear_statement`): a smooth radial
bump of mass one in the annulus `ρ₁ < ‖y‖ < ρ₂`. It is a bump in the squared radius, normalized. -/
theorem exists_smoothAnnularSmear (ρ₁ ρ₂ : ℝ) (h₁ : 0 < ρ₁) (h₁₂ : ρ₁ < ρ₂) :
    ∃ η : Phys → ℝ, SmoothAnnularSmear η ρ₁ ρ₂ := by
  have hsq : ρ₁ ^ 2 < ρ₂ ^ 2 := pow_lt_pow_left₀ h₁₂ h₁.le two_ne_zero
  set c : ℝ := (ρ₁ ^ 2 + ρ₂ ^ 2) / 2 with hc
  let f : ContDiffBump c :=
    ⟨(ρ₂ ^ 2 - ρ₁ ^ 2) / 4, (ρ₂ ^ 2 - ρ₁ ^ 2) / 2, by linarith, by linarith⟩
  set ψ : Phys → ℝ := fun y => f (‖y‖ ^ 2) with hψ
  have hψ_smooth : ContDiff ℝ ∞ ψ := f.contDiff.comp (contDiff_norm_sq ℝ)
  have hψ_cont : Continuous ψ := hψ_smooth.continuous
  have hψ_nn : ∀ y, 0 ≤ ψ y := fun y => f.nonneg
  have hψ_le : ∀ y, ψ y ≤ 1 := fun y => f.le_one
  have hψ_rad : ∀ x y, ‖x‖ = ‖y‖ → ψ x = ψ y := fun x y hxy => by simp only [ψ, hxy]
  have hψ_supp : ∀ y, ψ y ≠ 0 → ρ₁ < ‖y‖ ∧ ‖y‖ < ρ₂ := by
    intro y hy
    have hmem : ‖y‖ ^ 2 ∈ Function.support f := hy
    rw [f.support_eq, Real.ball_eq_Ioo] at hmem
    obtain ⟨hlo, hhi⟩ := hmem
    have hlo' : ρ₁ ^ 2 < ‖y‖ ^ 2 := by
      have : c - f.rOut = ρ₁ ^ 2 := by simp only [hc, f]; ring
      linarith
    have hhi' : ‖y‖ ^ 2 < ρ₂ ^ 2 := by
      have : c + f.rOut = ρ₂ ^ 2 := by simp only [hc, f]; ring
      linarith
    exact ⟨lt_of_pow_lt_pow_left₀ 2 (norm_nonneg y) hlo',
      lt_of_pow_lt_pow_left₀ 2 (h₁.le.trans h₁₂.le) hhi'⟩
  have hψ_compact : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ρ₂)
      (fun y hy => mem_closedBall_zero_iff.mpr (hψ_supp y hy).2.le)
  have hψ_int : Integrable ψ := hψ_cont.integrable_of_hasCompactSupport hψ_compact
  -- a point where `ψ = 1`
  set e₀ : Phys := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hc0 : 0 ≤ c := by positivity
  have hy₀ : ψ (Real.sqrt c • e₀) = 1 := by
    have hn : ‖Real.sqrt c • e₀‖ ^ 2 = c := by
      rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt hc0]
    simp only [ψ, hn]
    exact f.one_of_mem_closedBall (mem_closedBall_self f.rIn_pos.le)
  have hZ : 0 < ∫ y, ψ y :=
    hψ_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hψ_compact hψ_nn
      (by rw [hy₀]; exact one_ne_zero)
  set Z := ∫ y, ψ y
  have hsupp' : ∀ y, ψ y / Z ≠ 0 → ρ₁ < ‖y‖ ∧ ‖y‖ < ρ₂ := fun y hy =>
    hψ_supp y fun h0 => hy (by rw [h0, zero_div])
  have hmass : ∫ y, ψ y / Z = 1 := by
    rw [integral_div]
    exact div_self hZ.ne'
  refine ⟨fun y => ψ y / Z, ⟨?_, ?_, h₁₂⟩⟩
  · exact
      { radius_pos := h₁.trans h₁₂
        smooth := hψ_smooth.div_const Z
        radial := fun x y hxy => by simp only [hψ_rad x y hxy]
        nonneg := fun x => div_nonneg (hψ_nn x) hZ.le
        support_ball := fun y hy => mem_ball_zero_iff.mpr (hsupp' y hy).2
        integrable := hψ_int.div_const Z
        mass_one := hmass }
  · exact
      { pos := h₁
        le := h₁₂.le
        meas := hψ_cont.measurable.div_const Z
        nonneg := fun x => div_nonneg (hψ_nn x) hZ.le
        bdd := ⟨1 / Z, fun y => div_le_div_of_nonneg_right (hψ_le y) hZ.le⟩
        radial := fun x y hxy => by simp only [hψ_rad x y hxy]
        support := fun y hy => ⟨(hsupp' y hy).1.le, (hsupp' y hy).2.le⟩
        mass := hmass }

/-! ## The radial primitive `Θ`: values and radial form -/

/-- `Θ` is radial. -/
theorem smearTheta_radial (η : Phys → ℝ) (x y : Phys) (hxy : ‖x‖ = ‖y‖) :
    smearTheta η x = smearTheta η y := by
  simp only [smearTheta, hxy]

/-- `Θ` is nonnegative. -/
theorem smearTheta_nonneg (h : AnnularSmear η ρ₁ ρ₂) (y : Phys) : 0 ≤ smearTheta η y :=
  mul_nonneg (by positivity) (integral_nonneg fun z => div_nonneg (h.nonneg z) (by positivity))

/-- On the closed ball of radius `ρ₁`, `Θ` is the constant `Θ₀ = (3/4π) c₃`. -/
theorem smearTheta_inner (h : AnnularSmear η ρ₁ ρ₂) {y : Phys} (hy : ‖y‖ ≤ ρ₁) :
    smearTheta η y = 3 / (4 * Real.pi) * smearInvCubeMoment η := by
  rw [smearTheta, smearInvCubeMoment, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro z hz
  by_cases hη : η z = 0
  · rw [hη, zero_div]
  · exact absurd (hy.trans (h.support z hη).1) hz

/-- `Θ` vanishes on and outside the outer sphere of the annulus. -/
theorem smearTheta_eq_zero (h : SmoothAnnularSmear η ρ₁ ρ₂) {y : Phys} (hy : ρ₂ ≤ ‖y‖) :
    smearTheta η y = 0 := by
  rw [smearTheta, setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
  intro z hz
  by_cases hη : η z = 0
  · rw [hη, zero_div]
  · exact absurd (hy.trans hz) (not_le.mpr (mem_ball_zero_iff.mp (h.green.support_ball hη)))

/-- The radial profile `σ ↦ η(σ e₀)/σ` of the derivative of `Θ`. -/
private def thetaProfile (η : Phys → ℝ) (σ : ℝ) : ℝ :=
  η (σ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) / σ

private theorem norm_smul_e₀ (σ : ℝ) :
    ‖σ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = |σ| := by
  simp [norm_smul]

private theorem thetaProfile_norm (h : AnnularSmear η ρ₁ ρ₂) (y : Phys) :
    thetaProfile η ‖y‖ = η y / ‖y‖ := by
  rw [thetaProfile, h.radial _ y (by rw [norm_smul_e₀, abs_norm])]

private theorem thetaProfile_eq_zero (h : AnnularSmear η ρ₁ ρ₂) {σ : ℝ} (hσ : ρ₂ < σ) :
    thetaProfile η σ = 0 := by
  have hη : η (σ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 0 := by
    by_contra hne
    have hle := (h.support _ hne).2
    rw [norm_smul_e₀, abs_of_pos ((h.pos.trans_le h.le).trans hσ)] at hle
    linarith
  rw [thetaProfile, hη, zero_div]

private theorem thetaProfile_eq_zero_of_lt (h : AnnularSmear η ρ₁ ρ₂) {σ : ℝ} (hσ : |σ| < ρ₁) :
    thetaProfile η σ = 0 := by
  have hη : η (σ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 0 := by
    by_contra hne
    have hle := (h.support _ hne).1
    rw [norm_smul_e₀] at hle
    linarith
  rw [thetaProfile, hη, zero_div]

/-- The profile is smooth: it vanishes near `0`. -/
private theorem contDiff_thetaProfile (h : SmoothAnnularSmear η ρ₁ ρ₂) :
    ContDiff ℝ ∞ (thetaProfile η) := by
  have hg : ContDiff ℝ ∞ (fun σ : ℝ => η (σ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) :=
    h.green.smooth.comp (contDiff_id.smul contDiff_const)
  refine contDiff_iff_contDiffAt.mpr fun σ => ?_
  by_cases hσ : σ = 0
  · subst hσ
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hball : ∀ᶠ σ : ℝ in 𝓝 0, |σ| < ρ₁ :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds
        (show |(0 : ℝ)| < ρ₁ by rw [abs_zero]; exact h.annular.pos)
    filter_upwards [hball] with σ hσ
    exact thetaProfile_eq_zero_of_lt h.annular hσ
  · exact hg.contDiffAt.div contDiffAt_id hσ

/-- `t ↦ 3 ∫_t^{ρ₂} η̃(σ)/σ dσ`, the radial form of `Θ`. -/
private def thetaRadial (η : Phys → ℝ) (ρ₂ t : ℝ) : ℝ := 3 * ∫ σ in t..ρ₂, thetaProfile η σ

private theorem integral_Ioi_thetaProfile (h : AnnularSmear η ρ₁ ρ₂) (t : ℝ) :
    ∫ σ in Ioi t, thetaProfile η σ = ∫ σ in t..ρ₂, thetaProfile η σ := by
  rcases le_or_gt t ρ₂ with ht | ht
  · rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun σ hσ => thetaProfile_eq_zero h (lt_of_not_ge fun hle => hσ.2 ⟨hσ.1, hle⟩)
  · have h1 : ∫ σ in Ioi t, thetaProfile η σ = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun σ (hσ : σ ∈ Ioi t) =>
        thetaProfile_eq_zero h (ht.trans hσ)
    have h2 : ∫ σ in Ioc ρ₂ t, thetaProfile η σ = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun σ (hσ : σ ∈ Ioc ρ₂ t) =>
        thetaProfile_eq_zero h hσ.1
    rw [intervalIntegral.integral_of_ge ht.le, h1, h2, neg_zero]

/-- Polar coordinates: `Θ(y) = 3 ∫_{σ > |y|} η̃(σ)/σ dσ`. -/
private theorem smearTheta_eq_Ioi (h : AnnularSmear η ρ₁ ρ₂) (y : Phys) :
    smearTheta η y = 3 * ∫ σ in Ioi ‖y‖, thetaProfile η σ := by
  set e₀ : Phys := EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with he₀
  set F : ℝ → ℝ := fun σ => if ‖y‖ ≤ σ then η (σ • e₀) / σ ^ 3 else 0 with hF
  have hS : MeasurableSet {z : Phys | ‖y‖ ≤ ‖z‖} :=
    measurableSet_le measurable_const measurable_norm
  have hfin : Module.finrank ℝ Phys = 3 := by simp
  have hvol : (volume : Measure Phys).real (ball 0 1) = Real.pi * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp only [ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  have h1 : ∫ z in {z : Phys | ‖y‖ ≤ ‖z‖}, η z / ‖z‖ ^ 3 = ∫ z : Phys, F ‖z‖ := by
    rw [← integral_indicator hS]
    congr 1 with z
    by_cases hz : ‖y‖ ≤ ‖z‖
    · rw [indicator_of_mem (show z ∈ {z : Phys | ‖y‖ ≤ ‖z‖} from hz)]
      simp only [hF, hz, ↓reduceIte]
      rw [h.radial (‖z‖ • e₀) z (by rw [he₀, norm_smul_e₀, abs_norm])]
    · rw [indicator_of_notMem (show z ∉ {z : Phys | ‖y‖ ≤ ‖z‖} from hz)]
      simp only [hF, hz, ↓reduceIte]
  have h2 : ∫ σ in Ioi (0 : ℝ), σ ^ (3 - 1) • F σ = ∫ σ in Ioi ‖y‖, thetaProfile η σ := by
    have hcongr : ∀ σ ∈ Ioi (0 : ℝ),
        σ ^ (3 - 1) • F σ = (Ici ‖y‖).indicator (thetaProfile η) σ := by
      intro σ hσ
      have hσ0 : σ ≠ 0 := ne_of_gt hσ
      by_cases hle : ‖y‖ ≤ σ
      · rw [indicator_of_mem (show σ ∈ Ici ‖y‖ from hle)]
        simp only [hF, hle, ↓reduceIte, thetaProfile, smul_eq_mul, he₀]
        field_simp
        ring
      · rw [indicator_of_notMem (show σ ∉ Ici ‖y‖ from hle)]
        simp only [hF, hle, ↓reduceIte, smul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Ici]
    rcases (norm_nonneg y).eq_or_lt with h0 | hpos
    · rw [← h0, inter_eq_left.mpr Ioi_subset_Ici_self]
    · rw [inter_eq_right.mpr (Ici_subset_Ioi.mpr hpos), integral_Ici_eq_integral_Ioi]
  rw [smearTheta, h1, integral_fun_norm_addHaar (μ := (volume : Measure Phys)) F, hfin, hvol, h2]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  field_simp

private theorem smearTheta_eq_radial (h : AnnularSmear η ρ₁ ρ₂) (y : Phys) :
    smearTheta η y = thetaRadial η ρ₂ ‖y‖ := by
  rw [smearTheta_eq_Ioi h, integral_Ioi_thetaProfile h, thetaRadial]

private theorem hasDerivAt_thetaRadial (h : SmoothAnnularSmear η ρ₁ ρ₂) (t : ℝ) :
    HasDerivAt (thetaRadial η ρ₂) (-3 * thetaProfile η t) t := by
  have hk := (contDiff_thetaProfile h).continuous
  have hd := (intervalIntegral.integral_hasDerivAt_left (hk.intervalIntegrable t ρ₂)
    (hk.stronglyMeasurableAtFilter _ _) hk.continuousAt).const_mul 3
  rw [show -3 * thetaProfile η t = 3 * -thetaProfile η t by ring]
  exact hd

private theorem contDiff_thetaRadial (h : SmoothAnnularSmear η ρ₁ ρ₂) :
    ContDiff ℝ ∞ (thetaRadial η ρ₂) := by
  have hd := hasDerivAt_thetaRadial h
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (hd t).differentiableAt, ?_⟩
  have hder : deriv (thetaRadial η ρ₂) = fun t => -3 * thetaProfile η t :=
    funext fun t => (hd t).deriv
  rw [hder]
  exact contDiff_const.mul (contDiff_thetaProfile h)

/-- `Θ` is smooth: a smooth function of `‖y‖` off the origin, constant near the origin. -/
theorem contDiff_smearTheta (h : SmoothAnnularSmear η ρ₁ ρ₂) : ContDiff ℝ ∞ (smearTheta η) := by
  have hfun : smearTheta η = fun y => thetaRadial η ρ₂ ‖y‖ :=
    funext (smearTheta_eq_radial h.annular)
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  by_cases hy : y = 0
  · subst hy
    refine (contDiffAt_const (c := 3 / (4 * Real.pi) * smearInvCubeMoment η)).congr_of_eventuallyEq
      ?_
    filter_upwards [ball_mem_nhds (0 : Phys) h.annular.pos] with y hy
    exact smearTheta_inner h.annular (mem_ball_zero_iff.mp hy).le
  · rw [hfun]
    exact (contDiff_thetaRadial h).contDiffAt.comp y (contDiffAt_norm ℝ hy)

/-! ## The gradient of `Θ` (T2) -/

/-- The derivative of the Euclidean norm off the origin. -/
private theorem hasFDerivAt_norm_phys {y : Phys} (hy : y ≠ 0) :
    HasFDerivAt (fun y : Phys => ‖y‖) (‖y‖⁻¹ • innerSL ℝ y) y := by
  have hs := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy))
  have hfun : (fun x : Phys => √(‖x‖ ^ 2)) = fun x => ‖x‖ :=
    funext fun x => Real.sqrt_sq (norm_nonneg x)
  rw [hfun, Real.sqrt_sq (norm_nonneg y)] at hs
  convert hs using 1
  have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat]
  field_simp

/-- **(T2)** The gradient of `Θ`: at every `y`, `Θ` has derivative
`v ↦ -3 η(y) ⟪y, v⟫/‖y‖²` (which is `0` at the origin, where `Θ` is locally constant). -/
theorem hasFDerivAt_smearTheta (h : SmoothAnnularSmear η ρ₁ ρ₂) (y : Phys) :
    HasFDerivAt (smearTheta η) ((-3 * η y / ‖y‖ ^ 2) • innerSL ℝ y) y := by
  by_cases hy : y = 0
  · subst hy
    have hev : smearTheta η =ᶠ[𝓝 0] fun _ => 3 / (4 * Real.pi) * smearInvCubeMoment η := by
      filter_upwards [ball_mem_nhds (0 : Phys) h.annular.pos] with y hy
      exact smearTheta_inner h.annular (mem_ball_zero_iff.mp hy).le
    have h0 : ((-3 * η 0 / ‖(0 : Phys)‖ ^ 2) • innerSL ℝ (0 : Phys)) = 0 := by simp
    rw [h0]
    exact (hasFDerivAt_const _ _).congr_of_eventuallyEq hev
  · have hfun : smearTheta η = fun y => thetaRadial η ρ₂ ‖y‖ :=
      funext (smearTheta_eq_radial h.annular)
    have hc := (hasDerivAt_thetaRadial h ‖y‖).comp_hasFDerivAt y (hasFDerivAt_norm_phys hy)
    rw [hfun]
    refine hc.congr_fderiv ?_
    have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    rw [smul_smul, thetaProfile_norm h.annular]
    congr 1
    field_simp

/-- **(T2)**, applied: `DΘ(y) v = -3 η(y) ⟪y, v⟫/‖y‖²`. -/
theorem fderiv_smearTheta_apply (h : SmoothAnnularSmear η ρ₁ ρ₂) (y v : Phys) :
    fderiv ℝ (smearTheta η) y v = -3 * η y * ⟪y, v⟫_ℝ / ‖y‖ ^ 2 := by
  rw [(hasFDerivAt_smearTheta h y).fderiv, smul_apply, innerSL_apply_apply,
    smul_eq_mul]
  ring

/-! ## The enclosed mass of `Θ`, and `Θ` is a `GreenSmear` (T1) -/

/-- The volume of a closed ball of `ℝ³`. -/
private theorem volume_real_closedBall {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure Phys).real (closedBall 0 r) = 4 * Real.pi / 3 * r ^ 3 := by
  rw [Measure.real, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- **Enclosed mass of `Θ`** (Fubini): for `s ≥ 0`,
`∫_{‖y‖ ≤ s} Θ(y) dy = ∫ η(z) min(s, ‖z‖)³/‖z‖³ dz`. -/
theorem setIntegral_closedBall_smearTheta (h : AnnularSmear η ρ₁ ρ₂) {s : ℝ} (hs : 0 ≤ s) :
    ∫ y in closedBall (0 : Phys) s, smearTheta η y = ∫ z, η z * (min s ‖z‖ ^ 3 / ‖z‖ ^ 3) := by
  set c : ℝ := 3 / (4 * Real.pi) with hc
  set F : Phys → Phys → ℝ := fun y z =>
    if ‖y‖ ≤ min s ‖z‖ then c * (η z / ‖z‖ ^ 3) else 0 with hF
  have hF_nn : ∀ y z, 0 ≤ F y z := by
    intro y z
    simp only [hF]
    split_ifs
    · exact mul_nonneg (by positivity) (div_nonneg (h.nonneg z) (by positivity))
    · exact le_rfl
  have hslice : ∀ z, (fun y => F y z) =
      (closedBall (0 : Phys) (min s ‖z‖)).indicator (fun _ => c * (η z / ‖z‖ ^ 3)) := by
    intro z
    funext y
    by_cases hy : ‖y‖ ≤ min s ‖z‖
    · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hy)]
      simp only [hF, hy, ↓reduceIte]
    · rw [indicator_of_notMem (fun hm => hy (mem_closedBall_zero_iff.mp hm))]
      simp only [hF, hy, ↓reduceIte]
  have h1 : ∀ y, (closedBall (0 : Phys) s).indicator (smearTheta η) y = ∫ z, F y z := by
    intro y
    by_cases hy : ‖y‖ ≤ s
    · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hy), smearTheta, ← integral_const_mul,
        ← integral_indicator (measurableSet_le measurable_const measurable_norm)]
      congr 1 with z
      by_cases hz : ‖y‖ ≤ ‖z‖
      · rw [indicator_of_mem (show z ∈ {z : Phys | ‖y‖ ≤ ‖z‖} from hz)]
        simp only [hF, le_min hy hz, ↓reduceIte, hc]
      · rw [indicator_of_notMem (show z ∉ {z : Phys | ‖y‖ ≤ ‖z‖} from hz)]
        have hn : ¬‖y‖ ≤ min s ‖z‖ := fun h' => hz (h'.trans (min_le_right _ _))
        simp only [hF, hn, ↓reduceIte]
    · rw [indicator_of_notMem (fun hm => hy (mem_closedBall_zero_iff.mp hm))]
      have hzero : (fun z => F y z) = fun _ => 0 := by
        funext z
        have hn : ¬‖y‖ ≤ min s ‖z‖ := fun h' => hy (h'.trans (min_le_left _ _))
        simp only [hF, hn, ↓reduceIte]
      rw [hzero, integral_zero]
  have h3 : ∀ z, ∫ y, F y z = η z * (min s ‖z‖ ^ 3 / ‖z‖ ^ 3) := by
    intro z
    rw [hslice z, integral_indicator_const _ measurableSet_closedBall, smul_eq_mul,
      volume_real_closedBall (le_min hs (norm_nonneg z)), hc, div_eq_mul_inv (η z),
      div_eq_mul_inv (min s ‖z‖ ^ 3)]
    field_simp
  have hmeas : Measurable (Function.uncurry F) := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_le measurable_fst.norm (measurable_const.min measurable_snd.norm)
    · exact measurable_const.mul
        ((h.meas.comp measurable_snd).div (measurable_snd.norm.pow_const 3))
  have hint : Integrable (Function.uncurry F) ((volume : Measure Phys).prod volume) := by
    rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun z => ?_, ?_⟩
    · change Integrable (fun y => F y z) volume
      rw [hslice z]
      exact (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const measure_closedBall_lt_top.ne)
    · refine (integrable_smear_mul h (c := fun z => min s ‖z‖ ^ 3 / ‖z‖ ^ 3) (K := 1)
        (Measurable.aestronglyMeasurable (by fun_prop)) (fun z hz1 _ => ?_)).congr
        (Eventually.of_forall fun z => ?_)
      · have hr : 0 < ‖z‖ := h.pos.trans_le hz1
        have hm : min s ‖z‖ ^ 3 ≤ ‖z‖ ^ 3 :=
          pow_le_pow_left₀ (le_min hs hr.le) (min_le_right _ _) 3
        rw [abs_of_nonneg (by positivity)]
        exact div_le_one_of_le₀ hm (by positivity)
      · change η z * (min s ‖z‖ ^ 3 / ‖z‖ ^ 3) = ∫ y, ‖F y z‖
        simp only [Real.norm_of_nonneg (hF_nn _ _)]
        exact (h3 z).symm
  calc ∫ y in closedBall (0 : Phys) s, smearTheta η y
      = ∫ y, (closedBall (0 : Phys) s).indicator (smearTheta η) y :=
        (integral_indicator measurableSet_closedBall).symm
    _ = ∫ y, ∫ z, F y z := by
        congr 1 with y
        exact h1 y
    _ = ∫ z, ∫ y, F y z := integral_integral_swap hint
    _ = ∫ z, η z * (min s ‖z‖ ^ 3 / ‖z‖ ^ 3) := by
        congr 1 with z
        exact h3 z

/-- The enclosed mass of `Θ` in shell form: `m_Θ(s) = s³ ∫ η(z)/max(s, ‖z‖)³ dz` for `s > 0`. -/
theorem greenEnclosedMass_smearTheta (h : AnnularSmear η ρ₁ ρ₂) {s : ℝ} (hs : 0 < s) :
    greenEnclosedMass (smearTheta η) s = s ^ 3 * ∫ z, η z / max s ‖z‖ ^ 3 := by
  rw [greenEnclosedMass, setIntegral_closedBall_smearTheta h hs.le, ← integral_const_mul]
  congr 1 with z
  by_cases hz : η z = 0
  · simp [hz]
  have hr : 0 < ‖z‖ := h.pos.trans_le (h.support z hz).1
  rcases le_total s ‖z‖ with hle | hle
  · rw [min_eq_left hle, max_eq_right hle]
    field_simp
  · rw [min_eq_right hle, max_eq_left hle]
    field_simp

/-- `Θ` has mass one. -/
theorem integral_smearTheta (h : SmoothAnnularSmear η ρ₁ ρ₂) : ∫ y, smearTheta η y = 1 := by
  have hρ₂ : 0 ≤ ρ₂ := h.annular.pos.le.trans h.annular.le
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : Phys) ρ₂)
    fun y hy => smearTheta_eq_zero h (le_of_lt (by simpa using hy)),
    setIntegral_closedBall_smearTheta h.annular hρ₂, ← h.annular.mass]
  congr 1 with z
  by_cases hz : η z = 0
  · rw [hz, zero_mul]
  · have hr : 0 < ‖z‖ := h.annular.pos.trans_le (h.annular.support z hz).1
    rw [min_eq_right (h.annular.support z hz).2, div_self (pow_ne_zero 3 hr.ne'), mul_one]

/-- The support of `Θ` lies in the open ball of radius `ρ₂`. -/
theorem support_smearTheta_subset (h : SmoothAnnularSmear η ρ₁ ρ₂) :
    Function.support (smearTheta η) ⊆ ball 0 ρ₂ := fun _ hy =>
  mem_ball_zero_iff.mpr (lt_of_not_ge fun hge => hy (smearTheta_eq_zero h hge))

/-- **(T1)** `Θ` is a smooth radial probability supported in the ball of radius `ρ₂`. -/
theorem greenSmear_smearTheta (h : SmoothAnnularSmear η ρ₁ ρ₂) :
    GreenSmear ρ₂ (smearTheta η) where
  radius_pos := h.annular.pos.trans h.lt
  smooth := contDiff_smearTheta h
  radial := smearTheta_radial η
  nonneg := smearTheta_nonneg h.annular
  support_ball := support_smearTheta_subset h
  integrable := (contDiff_smearTheta h).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ρ₂)
      ((support_smearTheta_subset h).trans ball_subset_closedBall))
  mass_one := integral_smearTheta h

/-! ## The kernel of `Θ` (T3) -/

/-- The kernel of `Θ` vanishes on and outside the sphere of radius `ρ₂`. -/
theorem smearKernel_smearTheta_eq_zero (h : SmoothAnnularSmear η ρ₁ ρ₂) {w : Phys}
    (hw : ρ₂ ≤ ‖w‖) : smearKernel (smearTheta η) w = 0 := by
  rw [← pointShort_eq_smearKernel]
  exact pointShort_zero_outside newtonEnclosedMassLaw (greenSmear_smearTheta h) hw

/-- **(T3)** For `w ≠ 0` the kernel `K_Θ = 1/‖·‖ - Θ ∗ 1/‖·‖` has derivative
`(-1/‖w‖³ + ∫ η(y)/max(‖w‖, ‖y‖)³ dy) ⟪w, ·⟫` at `w`. Applied to `x` this is `D_η(x, w)`
(`fderiv_smearKernel_smearTheta_apply`). -/
theorem hasFDerivAt_smearKernel_smearTheta (h : SmoothAnnularSmear η ρ₁ ρ₂) {w : Phys}
    (hw : w ≠ 0) :
    HasFDerivAt (smearKernel (smearTheta η))
      ((-(1 / ‖w‖ ^ 3) + ∫ y, η y / max ‖w‖ ‖y‖ ^ 3) • innerSL ℝ w) w := by
  have hΘ := greenSmear_smearTheta h
  have hs : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set P : ℝ → ℝ := fun t => ∫ z, smearTheta η z / max t ‖z‖ with hP
  have hev : smearKernel (smearTheta η) =ᶠ[𝓝 w] (fun t => t⁻¹ - P t) ∘ fun w' => ‖w'‖ := by
    filter_upwards [eventually_ne_nhds hw] with w' hw'
    rw [smearKernel, NewtonShell.integral_newton_shell hΘ.smooth.continuous.measurable
      hΘ.nonneg hΘ.radial hw', one_div]
    rfl
  have hPd : HasDerivAt P (-(greenEnclosedMass (smearTheta η) ‖w‖) / ‖w‖ ^ 2) ‖w‖ :=
    NewtonShell.hasDerivAt_shell_potential hΘ.smooth.continuous hΘ.nonneg hΘ.integrable hs
  have hc := ((hasDerivAt_inv hs.ne').sub hPd).comp_hasFDerivAt w (hasFDerivAt_norm_phys hw)
  refine (hc.congr_of_eventuallyEq hev).congr_fderiv ?_
  rw [smul_smul, greenEnclosedMass_smearTheta h.annular hs]
  congr 1
  field_simp
  ring

/-- **(T3)**, applied: `DK_Θ(w) x = D_η(x, w)` for `w ≠ 0`. -/
theorem fderiv_smearKernel_smearTheta_apply (h : SmoothAnnularSmear η ρ₁ ρ₂) {w : Phys}
    (hw : w ≠ 0) (x : Phys) :
    fderiv ℝ (smearKernel (smearTheta η)) w x = smearDipole η x w := by
  rw [(hasFDerivAt_smearKernel_smearTheta h hw).fderiv, smul_apply, innerSL_apply_apply,
    smul_eq_mul, smearDipole_eq_shell h.annular x hw, real_inner_comm]

/-- **(T3)** The dipole kernel is the directional derivative of the kernel of `Θ`: for `w ≠ 0`,
`K_Θ` is differentiable at `w` and its derivative in the direction `x` is `D_η(x, w)`. -/
theorem smearKernel_smearTheta_fderiv (h : SmoothAnnularSmear η ρ₁ ρ₂) {w : Phys}
    (hw : w ≠ 0) :
    DifferentiableAt ℝ (smearKernel (smearTheta η)) w ∧
      ∀ x, fderiv ℝ (smearKernel (smearTheta η)) w x = smearDipole η x w :=
  ⟨(hasFDerivAt_smearKernel_smearTheta h hw).differentiableAt,
    fderiv_smearKernel_smearTheta_apply h hw⟩

end ThermalCrystals.Ground
