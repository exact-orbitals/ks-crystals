module

public import ThermalCrystals.Ground.SmearDipoleKernel
public import ThermalCrystals.Ground.TransportChart
public import ThermalCrystals.Ground.ChartCentre
public import ThermalCrystals.EuclideanCalculus

/-!
# The contact kernel

* `contactKernel t y = (1/‖y‖ - 1/t)₊`, the kernel `K_t`.
* `NuclearSup`, `NuclearHolder`: the sup and Hölder bounds on the chart balls about the nuclei.
* `pointShortMass_greenSmear`: for a `GreenSmear b η`, the Ewald mass
  `∫ pointShort η` is `(2π/3) m₂(η)`.
* `smearKernel_le_contactKernel`: for a `GreenSmear b η` and `b ≤ t`,
  `0 ≤ K_η(y) ≤ K_t(y)` for `y ≠ 0`.
* `integral_contactKernel`: `∫ ‖y‖^β K_t(y) dy = 4π t^(2+β)/((β+2)(β+3))` for `β ≥ 0`;
  `integral_contactKernel_unweighted`: `∫ K_t = (2π/3) t²`.

Proof. Newton's theorem (`NewtonShell.integral_newton_shell`) and unit mass give, for `y ≠ 0`,
`K_η(y) = ∫ η(z) (1/‖y‖ - 1/max ‖y‖ ‖z‖) dz`. For `0 ≤ s ≤ t` the bracket lies in
`[0, K_t(y)]`, and for `s > 0` it equals `K_s(y)`. This gives the comparison of kernels directly,
and the Ewald mass by Fubini (dominated by `K_b(y) η(z)`) and `∫ K_s = (2π/3) s²`. The radial
integrals are computed in polar coordinates.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter

namespace ThermalCrystals.Ground

open Interacting

namespace Transport

/-! ## The contact kernel -/

/-- The contact kernel `K_t(y) = (1/|y| - 1/t)₊`. -/
def contactKernel (t : ℝ) (y : Phys) : ℝ := max (‖y‖⁻¹ - t⁻¹) 0

/-- The contact kernel is nonnegative. -/
theorem contactKernel_nonneg (t : ℝ) (y : Phys) : 0 ≤ contactKernel t y :=
  le_max_right _ _

/-- The contact kernel vanishes for `t ≤ ‖y‖`. -/
theorem contactKernel_eq_zero {t : ℝ} (ht : 0 < t) {y : Phys} (hy : t ≤ ‖y‖) :
    contactKernel t y = 0 := by
  have h : ‖y‖⁻¹ ≤ t⁻¹ := inv_anti₀ ht hy
  exact max_eq_right (by linarith)

/-- The contact kernel is measurable. -/
theorem measurable_contactKernel (t : ℝ) : Measurable (contactKernel t) :=
  (measurable_norm.inv.sub_const _).max measurable_const

/-- Newton bracket against the contact kernel: for `y ≠ 0` and `s ≤ t`,
`0 ≤ 1/‖y‖ - 1/max ‖y‖ s ≤ K_t(y)`. -/
private theorem newtonBracket_le_contactKernel {y : Phys} (hy : y ≠ 0) {s t : ℝ} (hst : s ≤ t) :
    0 ≤ 1 / ‖y‖ - 1 / max ‖y‖ s ∧ 1 / ‖y‖ - 1 / max ‖y‖ s ≤ contactKernel t y := by
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
  refine ⟨sub_nonneg.mpr (one_div_le_one_div_of_le hy' (le_max_left _ _)), ?_⟩
  by_cases hyt : ‖y‖ < t
  · have hmax : max ‖y‖ s ≤ t := max_le hyt.le hst
    have h1 : 1 / t ≤ 1 / max ‖y‖ s :=
      one_div_le_one_div_of_le (hy'.trans_le (le_max_left _ _)) hmax
    refine le_max_of_le_left ?_
    simp only [one_div] at h1 ⊢
    linarith
  · rw [max_eq_left (hst.trans (not_lt.mp hyt)), sub_self]
    exact contactKernel_nonneg t y

/-- For `s > 0` and `y ≠ 0` the Newton bracket is the contact kernel:
`1/‖y‖ - 1/max ‖y‖ s = K_s(y)`. -/
theorem newtonBracket_eq_contactKernel {y : Phys} (hy : y ≠ 0) {s : ℝ} (hs : 0 < s) :
    1 / ‖y‖ - 1 / max ‖y‖ s = contactKernel s y := by
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
  by_cases hys : ‖y‖ ≤ s
  · have h : s⁻¹ ≤ ‖y‖⁻¹ := inv_anti₀ hy' hys
    rw [max_eq_right hys, contactKernel, max_eq_left (by linarith), one_div, one_div]
  · have h : ‖y‖⁻¹ ≤ s⁻¹ := inv_anti₀ hs (not_le.mp hys).le
    rw [max_eq_left (not_le.mp hys).le, sub_self, contactKernel, max_eq_right (by linarith)]

/-! ## Radial integrals -/

/-- The radial profile of `‖y‖^β K_t(y)` in polar coordinates: for `s > 0`,
`s² s^β (1/s - 1/t)₊ = 1_{(0,t]}(s) (s^(β+1) - s^(β+2)/t)`. -/
private theorem contactKernel_radial_profile {t β s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    s ^ (3 - 1) • (s ^ β * max (s⁻¹ - t⁻¹) 0) =
      (Ioc (0 : ℝ) t).indicator (fun u => u ^ (β + 1) - u ^ (β + 2) / t) s := by
  by_cases hst : s ≤ t
  · rw [indicator_of_mem (show s ∈ Ioc (0 : ℝ) t from ⟨hs, hst⟩)]
    have hinv : t⁻¹ ≤ s⁻¹ := inv_anti₀ hs hst
    rw [max_eq_left (by linarith), smul_eq_mul, Real.rpow_add_one hs.ne', Real.rpow_add hs,
      Real.rpow_two]
    field_simp
  · rw [indicator_of_notMem (fun h : s ∈ Ioc (0 : ℝ) t => hst h.2)]
    have hinv : s⁻¹ ≤ t⁻¹ := inv_anti₀ ht (not_le.mp hst).le
    rw [max_eq_right (by linarith), mul_zero, smul_zero]

/-- The weighted radial integrals of the contact kernel: for `t > 0` and `β ≥ 0`,
`∫ ‖y‖^β K_t(y) dy = 4π t^(2+β)/((β+2)(β+3))`. -/
theorem integral_contactKernel (t : ℝ) (ht : 0 < t) (β : ℝ) (hβ : 0 ≤ β) :
    ∫ y : Phys, ‖y‖ ^ β * contactKernel t y =
      4 * Real.pi * t ^ (2 + β) / ((β + 2) * (β + 3)) := by
  have hfin : Module.finrank ℝ Phys = 3 := by simp
  have hvol : (volume : Measure Phys).real (ball 0 1) = Real.pi * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp only [ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  have h1 : IntervalIntegrable (fun u : ℝ => u ^ (β + 1)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 : IntervalIntegrable (fun u : ℝ => u ^ (β + 2) / t) volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).div_const t
  have hrad : ∫ s in Ioi (0 : ℝ), s ^ (3 - 1) • (s ^ β * max (s⁻¹ - t⁻¹) 0) =
      t ^ (β + 2) / ((β + 2) * (β + 3)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs => contactKernel_radial_profile ht hs),
      setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right Ioc_subset_Ioi_self, ← intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_div,
      integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith), Real.zero_rpow (by linarith),
      show β + 1 + 1 = β + 2 by ring, Real.rpow_add_one ht.ne' (β + 2)]
    have hb2 : β + 2 ≠ 0 := by linarith
    have hb3 : β + 2 + 1 ≠ 0 := by linarith
    have hb3' : β + 3 ≠ 0 := by linarith
    field_simp
    ring
  unfold contactKernel
  rw [integral_fun_norm_addHaar (μ := (volume : Measure Phys))
      (fun s : ℝ => s ^ β * max (s⁻¹ - t⁻¹) 0), hfin, hvol, hrad,
    show (2 : ℝ) + β = β + 2 by ring]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  have hb2 : β + 2 ≠ 0 := by linarith
  have hb3 : β + 3 ≠ 0 := by linarith
  field_simp

/-- The weighted contact kernel `‖y‖^β K_t(y)` is integrable for `t > 0` and `β ≥ 0`. -/
theorem integrable_norm_rpow_mul_contactKernel {t : ℝ} (ht : 0 < t) {β : ℝ} (hβ : 0 ≤ β) :
    Integrable (fun y : Phys => ‖y‖ ^ β * contactKernel t y) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_contactKernel t ht β hβ]
  have hp : 0 < t ^ (2 + β) := Real.rpow_pos_of_pos ht _
  have hq : 0 < (β + 2) * (β + 3) := by positivity
  exact (div_pos (mul_pos (by positivity) hp) hq).ne'

/-- The contact kernel is integrable for `t > 0`. -/
theorem integrable_contactKernel {t : ℝ} (ht : 0 < t) : Integrable (contactKernel t) := by
  refine (integrable_norm_rpow_mul_contactKernel ht le_rfl).congr (ae_of_all _ fun y => ?_)
  change ‖y‖ ^ (0 : ℝ) * contactKernel t y = contactKernel t y
  rw [Real.rpow_zero, one_mul]

/-- `∫ K_t = (2π/3) t²` for `t > 0`. -/
theorem integral_contactKernel_unweighted {t : ℝ} (ht : 0 < t) :
    ∫ y : Phys, contactKernel t y = 2 * Real.pi / 3 * t ^ 2 := by
  have h := integral_contactKernel t ht 0 le_rfl
  simp only [Real.rpow_zero, one_mul, add_zero, zero_add] at h
  rw [h, Real.rpow_two]
  ring

/-! ## The smear kernel of a `GreenSmear` -/

/-- Newton's theorem for a `GreenSmear`: off the origin the smear kernel is
`∫ η(z) (1/‖y‖ - 1/max ‖y‖ ‖z‖) dz`, with an integrable integrand. -/
theorem smearKernel_eq_integral_of_greenSmear {b : ℝ} {η : Phys → ℝ}
    (hη : GreenSmear b η) {y : Phys} (hy : y ≠ 0) :
    smearKernel η y = (∫ z, η z * (1 / ‖y‖ - 1 / max ‖y‖ ‖z‖)) ∧
      Integrable (fun z => η z * (1 / ‖y‖ - 1 / max ‖y‖ ‖z‖)) := by
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hmeas : Measurable η := hη.smooth.continuous.measurable
  have hmax : Integrable (fun z => η z / max ‖y‖ ‖z‖) := by
    refine (hη.integrable.div_const ‖y‖).mono'
      (hmeas.div (measurable_const.max measurable_norm)).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (hη.nonneg z) (hy'.le.trans (le_max_left _ _)))]
    exact div_le_div_of_nonneg_left (hη.nonneg z) hy' (le_max_left _ _)
  have hfun : (fun z => η z * (1 / ‖y‖ - 1 / max ‖y‖ ‖z‖)) =
      fun z => η z / ‖y‖ - η z / max ‖y‖ ‖z‖ := by
    funext z
    ring
  have hint : Integrable (fun z => η z * (1 / ‖y‖ - 1 / max ‖y‖ ‖z‖)) := by
    rw [hfun]
    exact (hη.integrable.div_const _).sub hmax
  refine ⟨?_, hint⟩
  rw [hfun, integral_sub (hη.integrable.div_const _) hmax, integral_div, hη.mass_one, smearKernel,
    NewtonShell.integral_newton_shell hmeas hη.nonneg hη.radial hy]

/-- The smear kernel of a `GreenSmear` of radius `b ≤ t` lies between `0` and the
contact kernel `K_t` off the origin. -/
theorem smearKernel_le_contactKernel (b : ℝ) (η : Phys → ℝ) (hη : GreenSmear b η) (t : ℝ)
    (hbt : b ≤ t) (y : Phys) (hy : y ≠ 0) :
    0 ≤ smearKernel η y ∧ smearKernel η y ≤ contactKernel t y := by
  obtain ⟨heq, hint⟩ := smearKernel_eq_integral_of_greenSmear hη hy
  have hpt : ∀ z, 0 ≤ η z * (1 / ‖y‖ - 1 / max ‖y‖ ‖z‖) ∧
      η z * (1 / ‖y‖ - 1 / max ‖y‖ ‖z‖) ≤ η z * contactKernel t y := by
    intro z
    by_cases hz : η z = 0
    · simp [hz]
    · have hzb : ‖z‖ < b := mem_ball_zero_iff.mp (hη.support_ball hz)
      obtain ⟨h0, h1⟩ := newtonBracket_le_contactKernel hy (hzb.le.trans hbt)
      exact ⟨mul_nonneg (hη.nonneg z) h0, mul_le_mul_of_nonneg_left h1 (hη.nonneg z)⟩
  rw [heq]
  refine ⟨integral_nonneg fun z => (hpt z).1, ?_⟩
  calc ∫ z, η z * (1 / ‖y‖ - 1 / max ‖y‖ ‖z‖)
      ≤ ∫ z, η z * contactKernel t y :=
        integral_mono hint (hη.integrable.mul_const _) fun z => (hpt z).2
    _ = contactKernel t y := by rw [integral_mul_const, hη.mass_one, one_mul]

/-- The radial integral of the Newton bracket: for `s > 0`,
`∫ (1/‖y‖ - 1/max ‖y‖ s) dy = (2π/3) s²`. -/
private theorem integral_newtonBracket {s : ℝ} (hs : 0 < s) :
    ∫ y : Phys, (1 / ‖y‖ - 1 / max ‖y‖ s) = 2 * Real.pi / 3 * s ^ 2 := by
  rw [← integral_contactKernel_unweighted hs]
  exact integral_congr_ae (ae_phys_ne_zero.mono fun y hy => newtonBracket_eq_contactKernel hy hs)

/-- The Ewald mass of a `GreenSmear` is `(2π/3)` times its second moment. -/
theorem pointShortMass_greenSmear (b : ℝ) (η : Phys → ℝ) (hη : GreenSmear b η) :
    pointShortMass η = 2 * Real.pi / 3 * smearSecondMoment η := by
  have hb := hη.radius_pos
  have hprod : Integrable (Function.uncurry fun y z : Phys => η z * (1 / ‖y‖ - 1 / max ‖y‖ ‖z‖))
      ((volume : Measure Phys).prod (volume : Measure Phys)) := by
    have hdom : Integrable (fun p : Phys × Phys => contactKernel b p.1 * η p.2)
        ((volume : Measure Phys).prod (volume : Measure Phys)) :=
      (integrable_contactKernel hb).mul_prod hη.integrable
    have hmeas : Measurable (Function.uncurry fun y z : Phys =>
        η z * (1 / ‖y‖ - 1 / max ‖y‖ ‖z‖)) :=
      (hη.smooth.continuous.measurable.comp measurable_snd).mul
        ((measurable_const.div measurable_fst.norm).sub
          (measurable_const.div (measurable_fst.norm.max measurable_snd.norm)))
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_phys_ne_zero] with p hp
    change ‖η p.2 * (1 / ‖p.1‖ - 1 / max ‖p.1‖ ‖p.2‖)‖ ≤ contactKernel b p.1 * η p.2
    by_cases hz : η p.2 = 0
    · rw [hz, zero_mul, norm_zero, mul_zero]
    · have hzb : ‖p.2‖ < b := mem_ball_zero_iff.mp (hη.support_ball hz)
      obtain ⟨h0, h1⟩ := newtonBracket_le_contactKernel hp hzb.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hη.nonneg _) h0), mul_comm]
      exact mul_le_mul_of_nonneg_right h1 (hη.nonneg _)
  calc pointShortMass η = ∫ y, smearKernel η y := by
        rw [pointShortMass, pointShort_eq_smearKernel]
    _ = ∫ y, ∫ z, η z * (1 / ‖y‖ - 1 / max ‖y‖ ‖z‖) :=
        integral_congr_ae (ae_phys_ne_zero.mono fun y hy =>
          (smearKernel_eq_integral_of_greenSmear hη hy).1)
    _ = ∫ z, ∫ y, η z * (1 / ‖y‖ - 1 / max ‖y‖ ‖z‖) := integral_integral_swap hprod
    _ = ∫ z, 2 * Real.pi / 3 * (‖z‖ ^ 2 * η z) := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        change ∫ y, η z * (1 / ‖y‖ - 1 / max ‖y‖ ‖z‖) = 2 * Real.pi / 3 * (‖z‖ ^ 2 * η z)
        rcases eq_or_ne z 0 with rfl | hz
        · simp
        · rw [integral_const_mul, integral_newtonBracket (norm_pos_iff.mpr hz)]
          ring
    _ = 2 * Real.pi / 3 * smearSecondMoment η := by
        rw [integral_const_mul, smearSecondMoment]

/-! ## The density near the nuclei on the supercell torus -/

section NuclearBounds

variable {Λ : Lattice}

/-- **Sup bound at the nuclei.** On the chart ball of radius `r₀` about every crystal nucleus within
distance `r` of `c`, the density representative is bounded by `C₂`. -/
def NuclearSup (M : NeutralMotif Λ) (S : Lattice) (c : Phys) (r : ℝ) (ρ : Cell → ℝ)
    (C₂ r₀ : ℝ) : Prop :=
  ∀ p : (_ : M.Site) × (Fin 3 → ℤ), ‖crystalNucleus M p - c‖ ≤ r →
    ∀ y : Phys, ‖y‖ ≤ r₀ → |ρ (reducePosition S (crystalNucleus M p + y))| ≤ C₂

/-- **Hölder bound at the nuclei.** The sup bound, and on the chart ball of radius `r₀` about each
nucleus `R` the bound `|ρ(R + y) - ρ(R)| ≤ C₂ |y|^β`. -/
def NuclearHolder (M : NeutralMotif Λ) (S : Lattice) (c : Phys) (r : ℝ) (ρ : Cell → ℝ)
    (C₂ β r₀ : ℝ) : Prop :=
  NuclearSup M S c r ρ C₂ r₀ ∧
    ∀ p : (_ : M.Site) × (Fin 3 → ℤ), ‖crystalNucleus M p - c‖ ≤ r →
      ∀ y : Phys, ‖y‖ ≤ r₀ →
        |ρ (reducePosition S (crystalNucleus M p + y)) - ρ (reducePosition S (crystalNucleus M p))| ≤
          C₂ * ‖y‖ ^ β

end NuclearBounds

end Transport

end ThermalCrystals.Ground
