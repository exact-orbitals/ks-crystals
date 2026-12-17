import ThermalCrystals.Ground.AxisBootstrapWeakPoisson
import ThermalCrystals.Ground.AxisBootstrapSource
import ThermalCrystals.Ground.AxisBootstrapRadialPolynomial
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import ThermalCrystals.Ground.SphericalHarmonicComplete
import ThermalCrystals.NewtonShellLaw
import ThermalCrystals.Ground.GenericAngularHarmonicTest
import ThermalCrystals.Ground.RadialPrimitiveProjectionReconstruction
import ThermalCrystals.Ground.PhysicalConormalLinearModes
import Mathlib.MeasureTheory.Measure.Prod
import ThermalCrystals.Ground.TheoremJStatements

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

noncomputable section

open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff Asymptotics InnerProductSpace Pointwise ComplexConjugate

namespace ThermalCrystals.Ground

open AxisBootstrap

abbrev pi1SphereMeasure : Measure (sphere (0 : Dim 1) 1) := (volume : Measure (Dim 1)).toSphere

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def pi1 (f : Chart k → E) (z : Chart k) : E :=
  if z.2 = 0 then 0 else
    (3 / (4 * Real.pi)) • ∫ θ : sphere (0 : Dim 1) 1,
      inner ℝ (‖z.2‖⁻¹ • z.2) (θ : Dim 1) • f (z.1, ‖z.2‖ • (θ : Dim 1)) ∂pi1SphereMeasure

@[simp] theorem pi1_axis (f : Chart k → E) (X : Dim (2 * k + 1)) : pi1 f (X, 0) = 0 := by
  simp [pi1]

theorem pi1_eq_zero_of_outside_closedBall {f : Chart k → E} {R : ℝ}
    (hf : ∀ z, R < ‖z‖ → f z = 0) {z : Chart k} (hz : R < ‖z‖) : pi1 f z = 0 := by
  by_cases hy : z.2 = 0
  · simp [pi1, hy]
  · simp only [pi1, hy, ↓reduceIte, smul_eq_zero]
    right
    apply integral_eq_zero_of_ae
    apply Eventually.of_forall
    intro θ
    have hn : ‖(‖z.2‖ • (θ : Dim 1) : Dim 1)‖ = ‖z.2‖ := by
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), norm_eq_of_mem_sphere θ, mul_one]
    have hz' : R < ‖(z.1, ‖z.2‖ • (θ : Dim 1))‖ := by
      simpa [Prod.norm_def, hn] using hz
    simp [hf _ hz']

theorem pi1_hasCompactSupport {f : Chart k → E} {R : ℝ}
    (hf : ∀ z, R < ‖z‖ → f z = 0) : HasCompactSupport (pi1 f) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Chart k) R)
  intro z hz
  apply pi1_eq_zero_of_outside_closedBall hf
  simpa only [mem_closedBall, dist_zero_right, not_le] using hz

def truncateToEnvelope {α : Type*} (f : α → E) (M : α → ℝ) : α → E :=
  fun x => if ‖f x‖ ≤ M x then f x else 0

theorem norm_truncateToEnvelope_le {α : Type*} {f : α → E} {M : α → ℝ}
    (hM : ∀ x, 0 ≤ M x) (x : α) : ‖truncateToEnvelope f M x‖ ≤ M x := by
  by_cases hx : ‖f x‖ ≤ M x
  · simp [truncateToEnvelope, hx]
  · simp [truncateToEnvelope, hx, hM x]

def sphereMapEquiv (R : Dim 1 ≃ₗᵢ[ℝ] Dim 1) : sphere (0 : Dim 1) 1 ≃ᵐ sphere (0 : Dim 1) 1 where
  toFun θ := ⟨R θ, by simpa using norm_eq_of_mem_sphere θ⟩
  invFun θ := ⟨R.symm θ, by simpa using norm_eq_of_mem_sphere θ⟩
  left_inv θ := Subtype.ext (R.symm_apply_apply θ)
  right_inv θ := Subtype.ext (R.apply_symm_apply θ)
  measurable_toFun := (R.continuous.comp continuous_subtype_val).measurable.subtype_mk
  measurable_invFun := (R.symm.continuous.comp continuous_subtype_val).measurable.subtype_mk

theorem measurePreserving_sphereMapEquiv (R : Dim 1 ≃ₗᵢ[ℝ] Dim 1) :
    MeasurePreserving (sphereMapEquiv R) pi1SphereMeasure pi1SphereMeasure := by
  let e := sphereMapEquiv R
  refine ⟨e.measurable, Measure.ext fun s hs => ?_⟩
  change Measure.map e pi1SphereMeasure s = pi1SphereMeasure s
  rw [Measure.map_apply e.measurable hs, Measure.toSphere_apply' _ (e.measurable hs),
    Measure.toSphere_apply' _ hs]
  have hcone : Ioo (0 : ℝ) 1 • ((↑) '' (e ⁻¹' s) : Set (Dim 1)) =
      R ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s) : Set (Dim 1)) := by
    ext z
    constructor
    · rintro ⟨r, hr, _, ⟨θ, hθ, rfl⟩, rfl⟩
      exact ⟨r, hr, e θ, ⟨e θ, hθ, rfl⟩, (R.map_smul r θ).symm⟩
    · rintro ⟨r, hr, _, ⟨θ, hθ, rfl⟩, hz⟩
      refine ⟨r, hr, e.symm θ, ⟨e.symm θ, by simpa using hθ, rfl⟩, ?_⟩
      change r • R.symm (θ : Dim 1) = z
      have h := congrArg R.symm hz
      simpa using h
  rw [hcone, (LinearIsometryEquiv.measurePreserving R).measure_preimage_emb
    R.toMeasurableEquiv.measurableEmbedding]

def unitProfile (r : ℝ) : ℝ := (Ioc (0 : ℝ) 1).indicator (fun _ => 1) r

theorem unitProfile_nonneg (r : ℝ) : 0 ≤ unitProfile r := by
  by_cases hr : r ∈ Ioc (0 : ℝ) 1 <;> simp [unitProfile, hr]

theorem slice_deriv {n : ℕ} (H : Dim n × ℝ → ℝ) (hH : Differentiable ℝ H) (X : Dim n) (s : ℝ) :
    deriv (fun t => H (X, t)) s = fderiv ℝ H (X, s) (0, 1) := by
  have hline : HasDerivAt (fun t => (X, t)) (0, 1) s := by
    simpa using (hasDerivAt_const s X).prodMk (hasDerivAt_id s)
  exact ((hH (X, s)).hasFDerivAt.comp_hasDerivAt s hline).deriv

theorem even_slice_deriv_neg {n : ℕ} (H : Dim n × ℝ → ℝ) (hH : Differentiable ℝ H)
    (heven : ∀ X s, H (X, -s) = H (X, s)) (X : Dim n) (s : ℝ) :
    fderiv ℝ H (X, -s) (0, 1) = -fderiv ℝ H (X, s) (0, 1) := by
  have h := deriv_comp_neg (fun t => H (X, t)) s
  have heq : (fun t => H (X, -t)) = (fun t => H (X, t)) := funext fun t => heven X t
  rw [heq, slice_deriv H hH, slice_deriv H hH] at h
  linarith

theorem odd_slice_deriv_neg {n : ℕ} (H : Dim n × ℝ → ℝ) (hH : Differentiable ℝ H)
    (hodd : ∀ X s, H (X, -s) = -H (X, s)) (X : Dim n) (s : ℝ) :
    fderiv ℝ H (X, -s) (0, 1) = fderiv ℝ H (X, s) (0, 1) := by
  have h := deriv_comp_neg (fun t => H (X, t)) s
  have heq : (fun t => H (X, -t)) = (fun t => -H (X, t)) := funext fun t => hodd X t
  rw [heq, slice_deriv H hH] at h
  have h' := deriv.neg (f := fun t => H (X, t)) (x := s)
  rw [slice_deriv H hH] at h'
  have heq' : (fun t => -H (X, t)) = -(fun t => H (X, t)) := rfl
  rw [← heq'] at h'
  linarith

def evenSecond {n : ℕ} (H : Dim n × ℝ → ℝ) (p : Dim n × ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in 0..1, fderiv ℝ (fun q => fderiv ℝ H q (0, 1)) (p.1, t * p.2) (0, 1)

theorem evenSecond_smooth {n : ℕ} (H : Dim n × ℝ → ℝ) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (evenSecond H) := by
  have hK : ContDiff ℝ ∞ (fun q => fderiv ℝ H q (0, 1)) :=
    (hH.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hD : ContDiff ℝ ∞ (fun q => fderiv ℝ (fun q => fderiv ℝ H q (0, 1)) q (0, 1)) :=
    (hK.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  rw [contDiff_infty]
  intro m
  have hF : ContDiff ℝ ((m : ℕ∞) : ℕ∞ω) (Function.uncurry fun (p : Dim n × ℝ) (t : ℝ) =>
      fderiv ℝ (fun q => fderiv ℝ H q (0, 1)) (p.1, t * p.2) (0, 1)) := by
    have heq : (Function.uncurry fun (p : Dim n × ℝ) (t : ℝ) =>
        fderiv ℝ (fun q => fderiv ℝ H q (0, 1)) (p.1, t * p.2) (0, 1)) =
        ((fun q => fderiv ℝ (fun q => fderiv ℝ H q (0, 1)) q (0, 1)) ∘
          fun p : (Dim n × ℝ) × ℝ => (p.1.1, p.2 * p.1.2)) := by
      funext p
      unfold Function.uncurry
      rw [Function.comp_def]
    rw [heq]
    exact (hD.comp (contDiff_fst.fst.prodMk (contDiff_snd.mul contDiff_fst.snd))).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hi := ContDiff.parametric_integral (μ := volume) (n := (m : ℕ∞)) (f :=
      fun (p : Dim n × ℝ) (t : ℝ) => fderiv ℝ (fun q => fderiv ℝ H q (0, 1)) (p.1, t * p.2) (0, 1))
    isCompact_Icc (s₀ := Icc (0 : ℝ) 1) Subset.rfl (by simp) hF
  have heq : evenSecond H = fun p : Dim n × ℝ => (1 / 2 : ℝ) *
      ∫ t in Icc (0 : ℝ) 1, fderiv ℝ (fun q => fderiv ℝ H q (0, 1)) (p.1, t * p.2) (0, 1) := by
    funext p
    simp [evenSecond, Function.comp_def, intervalIntegral.integral_of_le zero_le_one,
      restrict_Ioc_eq_restrict_Icc]
  rw [heq]
  exact contDiff_const.mul hi

theorem evenSecond_even {n : ℕ} (H : Dim n × ℝ → ℝ) (hH : ContDiff ℝ ∞ H)
    (heven : ∀ X s, H (X, -s) = H (X, s)) (X : Dim n) (s : ℝ) :
    evenSecond H (X, -s) = evenSecond H (X, s) := by
  have hK : ContDiff ℝ ∞ (fun q => fderiv ℝ H q (0, 1)) :=
    (hH.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hodd : ∀ X s, (fun q => fderiv ℝ H q (0, 1)) (X, -s) =
      -(fun q => fderiv ℝ H q (0, 1)) (X, s) := even_slice_deriv_neg H (hH.differentiable (by norm_num)) heven
  have hsecond := odd_slice_deriv_neg (fun q => fderiv ℝ H q (0, 1)) (hK.differentiable (by norm_num)) hodd
  simp only [evenSecond, neg_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  simpa only [mul_neg] using hsecond X (t * s)

theorem slice_deriv_eq_zero_of_even {n : ℕ} (H : Dim n × ℝ → ℝ) (hH : Differentiable ℝ H)
    (heven : ∀ X s, H (X, -s) = H (X, s)) (X : Dim n) :
    fderiv ℝ H (X, 0) (0, 1) = 0 := by
  have h := even_slice_deriv_neg H hH heven X 0
  simp only [neg_zero] at h
  linarith

theorem slice_deriv_eq_two_mul_evenSecond {n : ℕ} (H : Dim n × ℝ → ℝ) (hH : ContDiff ℝ ∞ H)
    (heven : ∀ X s, H (X, -s) = H (X, s)) (X : Dim n) (s : ℝ) :
    fderiv ℝ H (X, s) (0, 1) = 2 * s * evenSecond H (X, s) := by
  let K : Dim n × ℝ → ℝ := fun q => fderiv ℝ H q (0, 1)
  have hK : ContDiff ℝ ∞ K := (hH.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hD : ContDiff ℝ ∞ (fun q => fderiv ℝ K q (0, 1)) :=
    (hK.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hcont : ContinuousOn (fun t : ℝ => fderiv ℝ K (X, 0 + t • s) (0, 1)) (Icc (0 : ℝ) 1) := by
    exact hD.continuous.comp_continuousOn (by fun_prop)
  have hderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun u => K (X, u)) (fderiv ℝ K (X, 0 + t • s) (0, 1)) (0 + t • s) := by
    have hline : HasDerivAt (fun u => (X, u)) (0, 1) (0 + t • s) := by
      simpa using (hasDerivAt_const (0 + t • s) X).prodMk (hasDerivAt_id (0 + t • s))
    exact ((hK.differentiable (by norm_num)) (X, 0 + t • s)).hasFDerivAt.comp_hasDerivAt _ hline
  have hftc := intervalIntegral.integral_unitInterval_deriv_eq_sub
    (f := fun u => K (X, u)) (f' := fun u => fderiv ℝ K (X, u) (0, 1))
    (z₀ := (0 : ℝ)) (z₁ := s) hcont hderiv
  have hzero : K (X, 0) = 0 := slice_deriv_eq_zero_of_even H (hH.differentiable (by norm_num)) heven X
  simp only [zero_smul, zero_add, smul_eq_mul, hzero, sub_zero] at hftc
  change fderiv ℝ H (X, s) (0, 1) = 2 * s * evenSecond H (X, s)
  rw [evenSecond]
  change K (X, s) = 2 * s * ((1 / 2 : ℝ) * ∫ t in 0..1, fderiv ℝ K (X, t * s) (0, 1))
  rw [show 2 * s * ((1 / 2 : ℝ) * ∫ t in 0..1, fderiv ℝ K (X, t * s) (0, 1)) =
    s * ∫ t in 0..1, fderiv ℝ K (X, t * s) (0, 1) by ring]
  exact hftc.symm

theorem integral_sq_chord {r : ℝ} (hr : 0 < r) : (∫ u in -r..r, u ^ 2) = 2 * r ^ 3 / 3 := by
  rw [integral_pow]
  ring

theorem lintegral_sq_chord {r : ℝ} (hr : 0 < r) :
    (∫⁻ u in Ioo (-r) r, ENNReal.ofReal (u ^ 2)) = ENNReal.ofReal (2 * r ^ 3 / 3) := by
  have hint : IntegrableOn (fun u => u ^ 2) (Ioo (-r) r) :=
    ((continuous_pow 2).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun u => sq_nonneg u), restrict_Ioo_eq_restrict_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self hr.le), integral_sq_chord hr]

theorem integral_four_unitProfile : (∫ r in Ioi (0 : ℝ), r ^ 4 * unitProfile r) = 1 / 5 := by
  have hfun : (fun r => r ^ 4 * unitProfile r) = (Ioc (0 : ℝ) 1).indicator (fun r => r ^ 4) := by
    funext r
    by_cases hr : r ∈ Ioc (0 : ℝ) 1 <;> simp [unitProfile, hr]
  have hIoc : (volume.restrict (Ioi (0 : ℝ))).restrict (Ioc (0 : ℝ) 1) = volume.restrict (Ioc (0 : ℝ) 1) :=
    Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self
  rw [hfun, integral_indicator measurableSet_Ioc, hIoc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  norm_num

theorem lintegral_chord_sq_unitProfile {r : ℝ} (hr : 0 < r) :
    (∫⁻ u in Ioo (-r) r, ENNReal.ofReal r * ENNReal.ofReal (unitProfile r * u ^ 2)) =
      ENNReal.ofReal ((2 * r ^ 4 / 3) * unitProfile r) := by
  have hp (u : ℝ) : ENNReal.ofReal r * ENNReal.ofReal (unitProfile r * u ^ 2) =
      ENNReal.ofReal (unitProfile r) * (ENNReal.ofReal r * ENNReal.ofReal (u ^ 2)) := by
    calc ENNReal.ofReal r * ENNReal.ofReal (unitProfile r * u ^ 2) =
        ENNReal.ofReal (r * (unitProfile r * u ^ 2)) := (ENNReal.ofReal_mul hr.le).symm
      _ = ENNReal.ofReal (unitProfile r * (r * u ^ 2)) := by congr 1; ring
      _ = ENNReal.ofReal (unitProfile r) * ENNReal.ofReal (r * u ^ 2) :=
        ENNReal.ofReal_mul (unitProfile_nonneg r)
      _ = _ := by rw [ENNReal.ofReal_mul hr.le]
  simp_rw [hp]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sq_chord hr]
  calc ENNReal.ofReal (unitProfile r) * (ENNReal.ofReal r * ENNReal.ofReal (2 * r ^ 3 / 3)) =
      ENNReal.ofReal (unitProfile r) * ENNReal.ofReal (r * (2 * r ^ 3 / 3)) := by
        rw [ENNReal.ofReal_mul hr.le]
    _ = ENNReal.ofReal (unitProfile r * (r * (2 * r ^ 3 / 3))) :=
      (ENNReal.ofReal_mul (unitProfile_nonneg r)).symm
    _ = ENNReal.ofReal ((2 * r ^ 4 / 3) * unitProfile r) := by congr 1; ring

theorem integral_unitBall_sq_coord :
    (∫ x : Dim 1, unitProfile ‖x‖ * (x 0) ^ 2) = 4 * Real.pi / 15 := by
  have hp : Measurable (fun x : Dim 1 => unitProfile ‖x‖) :=
    (measurable_const.indicator measurableSet_Ioc).comp measurable_norm
  have hc : Continuous (fun x : Dim 1 => (x 0) ^ 2) := by fun_prop
  have hcoord (x : Dim 1) : |x 0| ≤ ‖x‖ := by
    have hs : |x 0| ^ 2 ≤ ∑ i, (x i) ^ 2 := by
      rw [sq_abs]
      exact Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ 0)
    have h := Real.sqrt_le_sqrt hs
    simpa [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs] using h
  have hdom : Integrable ((closedBall (0 : Dim 1) 1).indicator (fun _ => (1 : ℝ))) :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  have hint : Integrable (fun x : Dim 1 => unitProfile ‖x‖ * (x 0) ^ 2) := by
    apply hdom.mono' (hp.aestronglyMeasurable.mul hc.aestronglyMeasurable)
    apply ae_of_all
    intro x
    change ‖unitProfile ‖x‖ * (x 0) ^ 2‖ ≤ (closedBall (0 : Dim 1) 1).indicator (fun _ => (1 : ℝ)) x
    by_cases hx : ‖x‖ ∈ Ioc (0 : ℝ) 1
    · have hb : x ∈ closedBall (0 : Dim 1) 1 := mem_closedBall_zero_iff.mpr hx.2
      simp only [unitProfile, indicator_of_mem hx, one_mul, Real.norm_eq_abs, abs_abs,
        indicator_of_mem hb, Pi.one_apply]
      have h := hcoord x
      rw [abs_of_nonneg (sq_nonneg _)]
      have h' := h.trans hx.2
      have habs := abs_le.mp h'
      nlinarith [habs.1, habs.2, sq_nonneg (x 0)]
    · simp [unitProfile, hx, indicator_nonneg]
  have haxis := NewtonShell.lintegral_axis_radius
    (fun p : ℝ × ℝ => ENNReal.ofReal (unitProfile p.2 * p.1 ^ 2))
    (ENNReal.measurable_ofReal.comp
      (((measurable_const.indicator measurableSet_Ioc).comp measurable_snd).mul
        (measurable_fst.pow_const 2)))
  have hfour : IntegrableOn (fun r => r ^ 4 * unitProfile r) (Ioi (0 : ℝ)) := by
    have hfun : (fun r => r ^ 4 * unitProfile r) = (Ioc (0 : ℝ) 1).indicator (fun r => r ^ 4) := by
      funext r
      by_cases hr : r ∈ Ioc (0 : ℝ) 1 <;> simp [unitProfile, hr]
    rw [hfun]
    exact ((integrable_indicator_iff measurableSet_Ioc).mpr
      ((continuous_pow 4).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).integrableOn
  rw [← ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun x => mul_nonneg (unitProfile_nonneg _) (sq_nonneg _)) (by positivity)]
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x =>
    mul_nonneg (unitProfile_nonneg _) (sq_nonneg _))]
  change (∫⁻ y : Dim 1, ENNReal.ofReal (unitProfile ‖y‖ * (y 0) ^ 2)) =
    ENNReal.ofReal (4 * Real.pi / 15)
  rw [haxis, setLIntegral_congr_fun measurableSet_Ioi
    (fun r hr => lintegral_chord_sq_unitProfile hr)]
  have hfactor : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal ((2 * r ^ 4 / 3) * unitProfile r)) =
      ENNReal.ofReal (2 / 3 : ℝ) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 4 * unitProfile r) := by
    have hp (r : ℝ) : ENNReal.ofReal ((2 * r ^ 4 / 3) * unitProfile r) =
        ENNReal.ofReal (2 / 3 : ℝ) * ENNReal.ofReal (r ^ 4 * unitProfile r) := by
      rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 / 3 : ℝ))]
      congr 1
      ring
    simp_rw [hp, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [hfactor, ← ofReal_integral_eq_lintegral_ofReal hfour
    ((ae_restrict_mem measurableSet_Ioi).mono fun r hr =>
      mul_nonneg (pow_nonneg hr.le _) (unitProfile_nonneg r)), integral_four_unitProfile]
  rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 / 3 : ℝ)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi)]
  congr 1
  ring

theorem integral_sq_coord_sphere :
    (∫ θ : sphere (0 : Dim 1) 1, ((θ : Dim 1) 0) ^ 2 ∂pi1SphereMeasure) = 4 * Real.pi / 3 := by
  have hhom : ∀ c : ℝ, 0 < c → ∀ x : Dim 1, ((c • x) 0) ^ 2 = c ^ 2 * (x 0) ^ 2 := by
    intro c hc x
    simp [PiLp.smul_apply, smul_eq_mul, mul_pow]
  have H := integral_radial_mul_homogeneous (m := 2) (h := fun x : Phys => (x 0) ^ 2) hhom unitProfile
  change (∫ x : Dim 1, unitProfile ‖x‖ * (x 0) ^ 2) = _ at H
  norm_num only [Nat.reduceAdd, integral_unitBall_sq_coord, integral_four_unitProfile] at H
  apply mul_left_cancel₀ (show (1 / 5 : ℝ) ≠ 0 by norm_num)
  calc (1 / 5 : ℝ) * (∫ θ : sphere (0 : Dim 1) 1, ((θ : Dim 1) 0) ^ 2 ∂pi1SphereMeasure) =
      4 * Real.pi / 15 := H.symm
    _ = (1 / 5 : ℝ) * (4 * Real.pi / 3) := by ring

theorem integral_sq_inner_sphere (v : Dim 1) (hv : ‖v‖ = 1) :
    (∫ θ : sphere (0 : Dim 1) 1, (inner ℝ v (θ : Dim 1)) ^ 2 ∂pi1SphereMeasure) = 4 * Real.pi / 3 := by
  let e₀ : Dim 1 := EuclideanSpace.single 0 1
  let R : Dim 1 ≃ₗᵢ[ℝ] Dim 1 := Submodule.reflection (ℝ ∙ (v - e₀))ᗮ
  have hR : R v = e₀ := Submodule.reflection_sub (by simp [hv, e₀])
  have h := (measurePreserving_sphereMapEquiv R).integral_comp
    (sphereMapEquiv R).measurableEmbedding
    (fun θ : sphere (0 : Dim 1) 1 => (inner ℝ (R v) (θ : Dim 1)) ^ 2)
  dsimp [sphereMapEquiv] at h
  have h₁ : (∫ θ : sphere (0 : Dim 1) 1, (inner ℝ v (θ : Dim 1)) ^ 2 ∂pi1SphereMeasure) =
      ∫ θ : sphere (0 : Dim 1) 1, (inner ℝ (R v) (R (θ : Dim 1))) ^ 2 ∂pi1SphereMeasure := by
    apply integral_congr_ae
    filter_upwards with θ
    exact congrArg (· ^ 2) (R.inner_map_map v θ).symm
  have h₂ : (∫ θ : sphere (0 : Dim 1) 1, (inner ℝ (R v) (θ : Dim 1)) ^ 2 ∂pi1SphereMeasure) =
      ∫ θ : sphere (0 : Dim 1) 1, ((θ : Dim 1) 0) ^ 2 ∂pi1SphereMeasure := by
    rw [hR]
    apply integral_congr_ae
    filter_upwards with θ
    simp [e₀, EuclideanSpace.inner_single_left]
  exact h₁.trans (h.trans (h₂.trans integral_sq_coord_sphere))

def evenRadialDeriv {n : ℕ} (H : Dim n × ℝ → ℝ) (z : Dim n × Dim 1) :
    (Dim n × Dim 1) →L[ℝ] ℝ :=
  (fderiv ℝ H (z.1, ‖z.2‖)).comp
      ((ContinuousLinearMap.fst ℝ (Dim n) (Dim 1)).prod
        (0 : (Dim n × Dim 1) →L[ℝ] ℝ)) +
    (((2 : ℝ) * evenSecond H (z.1, ‖z.2‖)) • (innerSL ℝ z.2).comp
      (ContinuousLinearMap.snd ℝ (Dim n) (Dim 1)))

theorem hasFDerivAt_norm_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) : HasFDerivAt (fun y : E => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  convert h using 1
  · funext y
    exact (Real.sqrt_sq (norm_nonneg y)).symm
  · apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul,
      Real.sqrt_sq (norm_nonneg x)]
    field_simp [norm_ne_zero_iff.mpr hx] <;> simp [smul_eq_mul, mul_comm]

theorem hasFDerivAt_evenRadial_of_ne_zero {n : ℕ} (H : Dim n × ℝ → ℝ)
    (hH : ContDiff ℝ ∞ H) (heven : ∀ X s, H (X, -s) = H (X, s))
    (z : Dim n × Dim 1) (hz : z.2 ≠ 0) :
    HasFDerivAt (fun w : Dim n × Dim 1 => H (w.1, ‖w.2‖)) (evenRadialDeriv H z) z := by
  have hn : HasFDerivAt (fun w : Dim n × Dim 1 => (w.1, ‖w.2‖))
      ((ContinuousLinearMap.fst ℝ (Dim n) (Dim 1)).prod
        ((‖z.2‖⁻¹ • innerSL ℝ z.2).comp
          (ContinuousLinearMap.snd ℝ (Dim n) (Dim 1)))) z := by
    exact (ContinuousLinearMap.fst ℝ (Dim n) (Dim 1)).hasFDerivAt.prodMk
      ((hasFDerivAt_norm_unit hz).comp z
        (ContinuousLinearMap.snd ℝ (Dim n) (Dim 1)).hasFDerivAt)
  have hh := (hH.differentiable (by norm_num) (z.1, ‖z.2‖)).hasFDerivAt.comp z hn
  have hderiv : evenRadialDeriv H z = (fderiv ℝ H (z.1, ‖z.2‖)).comp
      ((ContinuousLinearMap.fst ℝ (Dim n) (Dim 1)).prod
        ((‖z.2‖⁻¹ • innerSL ℝ z.2).comp
          (ContinuousLinearMap.snd ℝ (Dim n) (Dim 1)))) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [Function.comp_apply, evenRadialDeriv,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.coe_smul', Pi.smul_apply]
    change (fderiv ℝ H (z.1, ‖z.2‖)) (v.1, 0) +
      2 * evenSecond H (z.1, ‖z.2‖) * inner ℝ z.2 v.2 =
        (fderiv ℝ H (z.1, ‖z.2‖)) (v.1, ‖z.2‖⁻¹ * inner ℝ z.2 v.2)
    rw [show (v.1, ‖z.2‖⁻¹ * inner ℝ z.2 v.2) =
      (v.1, 0) + (‖z.2‖⁻¹ * inner ℝ z.2 v.2) • (0, (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, slice_deriv_eq_two_mul_evenSecond H hH heven]
    have hnorm : ‖z.2‖ * ‖z.2‖⁻¹ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz)
    linear_combination (-(evenSecond H (z.1, ‖z.2‖) * inner ℝ z.2 v.2 * 2)) * hnorm
  simpa only [Function.comp_def, hderiv] using hh

theorem hasFDerivAt_evenRadial_zero {n : ℕ} (H : Dim n × ℝ → ℝ)
    (hH : ContDiff ℝ ∞ H) (heven : ∀ X s, H (X, -s) = H (X, s)) (X : Dim n) :
    HasFDerivAt (fun w : Dim n × Dim 1 => H (w.1, ‖w.2‖)) (evenRadialDeriv H (X, 0)) (X, 0) := by
  let T : Dim n × Dim 1 → Dim n × ℝ := fun z => (z.1, ‖z.2‖)
  have hT : Tendsto T (𝓝 ((X, 0) : Dim n × Dim 1)) (𝓝 ((X, 0) : Dim n × ℝ)) := by
    simpa only [T, norm_zero] using
      (show Continuous T by fun_prop).tendsto ((X, (0 : Dim 1)))
  have hH' := (hH.differentiable (by norm_num) (X, (0 : ℝ))).hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO] at hH'
  have hcomp := hH'.comp_tendsto hT
  have hbig : (fun z => T z - (X, 0)) =O[𝓝 (X, 0)] (fun z => z - (X, 0)) :=
    Asymptotics.IsBigO.of_bound 1 (.of_forall fun z => by simp [T, Prod.norm_def])
  have hs := slice_deriv_eq_zero_of_even H (hH.differentiable (by norm_num)) heven X
  rw [hasFDerivAt_iff_isLittleO]
  refine (hcomp.trans_isBigO hbig).congr' (.of_forall fun z => ?_) (.of_forall fun z => rfl)
  simp only [T, evenRadialDeriv, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, Prod.fst_zero, Prod.snd_zero, norm_zero,
    map_zero, zero_add, zero_sub, sub_zero]
  have hz : fderiv ℝ H (X, 0) (z.1 - X, ‖z.2‖) = fderiv ℝ H (X, 0) (z.1 - X, 0) := by
    rw [show (z.1 - X, ‖z.2‖) = (z.1 - X, 0) + (0, ‖z.2‖) by ext <;> simp,
      map_add, show ((0 : Dim n), ‖z.2‖) = ‖z.2‖ • ((0 : Dim n), (1 : ℝ)) by ext <;> simp,
      map_smul, hs, smul_zero, add_zero]
  simp [hz]

theorem differentiable_evenRadial {n : ℕ} (H : Dim n × ℝ → ℝ)
    (hH : ContDiff ℝ ∞ H) (heven : ∀ X s, H (X, -s) = H (X, s)) :
    Differentiable ℝ (fun z : Dim n × Dim 1 => H (z.1, ‖z.2‖)) := by
  intro z
  cases z with | mk X y =>
  by_cases hy : y = 0
  · subst y
    exact (hasFDerivAt_evenRadial_zero H hH heven X).differentiableAt
  · exact (hasFDerivAt_evenRadial_of_ne_zero H hH heven (X, y) hy).differentiableAt

theorem fderiv_evenRadial {n : ℕ} (H : Dim n × ℝ → ℝ)
    (hH : ContDiff ℝ ∞ H) (heven : ∀ X s, H (X, -s) = H (X, s))
    (z : Dim n × Dim 1) :
    fderiv ℝ (fun w : Dim n × Dim 1 => H (w.1, ‖w.2‖)) z = evenRadialDeriv H z := by
  cases z with | mk X y =>
  by_cases hy : y = 0
  · subst y
    exact (hasFDerivAt_evenRadial_zero H hH heven X).fderiv
  · exact (hasFDerivAt_evenRadial_of_ne_zero H hH heven (X, y) hy).fderiv

theorem even_fderiv_X {n : ℕ} (H : Dim n × ℝ → ℝ) (hH : Differentiable ℝ H)
    (heven : ∀ X s, H (X, -s) = H (X, s)) (X : Dim n) (v : Dim n) (s : ℝ) :
    fderiv ℝ H (X, -s) (v, 0) = fderiv ℝ H (X, s) (v, 0) := by
  let T : Dim n × ℝ → Dim n × ℝ := fun p => (p.1, -p.2)
  have hT : HasFDerivAt T (ContinuousLinearMap.fst ℝ (Dim n) ℝ |>.prod
      (-ContinuousLinearMap.snd ℝ (Dim n) ℝ)) (X, s) := by
    exact (ContinuousLinearMap.fst ℝ (Dim n) ℝ).hasFDerivAt.prodMk
      (-ContinuousLinearMap.snd ℝ (Dim n) ℝ).hasFDerivAt
  have hc := (hH (X, -s)).hasFDerivAt.comp (X, s) hT
  have heq : (fun p => H (T p)) = H := by
    funext p
    exact heven p.1 p.2
  simp only [Function.comp_def] at hc
  rw [heq] at hc
  rw [hc.fderiv]
  simp [T]

theorem contDiff_evenRadial {n : ℕ} (H : Dim n × ℝ → ℝ) (hH : ContDiff ℝ ∞ H)
    (heven : ∀ X s, H (X, -s) = H (X, s)) :
    ContDiff ℝ ∞ (fun z : Dim n × Dim 1 => H (z.1, ‖z.2‖)) := by
  rw [contDiff_infty]
  intro m
  induction m generalizing H with
  | zero =>
      exact contDiff_zero.mpr (differentiable_evenRadial H hH heven).continuous
  | succ m ih =>
      change ContDiff ℝ ((m : ℕ∞ω) + 1) (fun z : Dim n × Dim 1 => H (z.1, ‖z.2‖))
      rw [contDiff_succ_iff_fderiv_apply]
      refine ⟨differentiable_evenRadial H hH heven, by simp, fun v => ?_⟩
      simp only [fderiv_evenRadial H hH heven]
      have hv : ∀ X s, fderiv ℝ H (X, -s) (v.1, 0) = fderiv ℝ H (X, s) (v.1, 0) := by
        intro X s
        exact even_fderiv_X (H := H) (hH := hH.differentiable (by norm_num))
          (heven := heven) (X := X) (v := v.1) (s := s)
      have h₁ := ih (fun q => fderiv ℝ H q (v.1, 0))
        ((hH.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const) hv
      have hinner : ContDiff ℝ (m : ℕ∞ω)
          (fun z : Dim n × Dim 1 => inner ℝ z.2 v.2) :=
        ContDiff.inner ℝ contDiff_snd contDiff_const
      have h₂ : ContDiff ℝ (m : ℕ∞ω) (fun z : Dim n × Dim 1 =>
          (2 : ℝ) * (inner ℝ z.2 v.2 * evenSecond H (z.1, ‖z.2‖))) :=
        contDiff_const.mul (hinner.mul
          (ih (evenSecond H) (evenSecond_smooth H hH) (evenSecond_even H hH heven)))
      simpa [evenRadialDeriv, real_inner_comm, mul_assoc, mul_comm, mul_left_comm] using h₁.add h₂

theorem integral_inner_sphere_zero (v : Dim 1) :
    (∫ θ : sphere (0 : Dim 1) 1, inner ℝ v (θ : Dim 1) ∂pi1SphereMeasure) = 0 := by
  let R : Dim 1 ≃ₗᵢ[ℝ] Dim 1 := LinearIsometryEquiv.neg ℝ
  have h := (measurePreserving_sphereMapEquiv R).integral_comp
    (sphereMapEquiv R).measurableEmbedding
    (fun θ : sphere (0 : Dim 1) 1 => inner ℝ (R v) (θ : Dim 1))
  have heq : (∫ θ : sphere (0 : Dim 1) 1, inner ℝ v (θ : Dim 1) ∂pi1SphereMeasure) =
      -(∫ θ : sphere (0 : Dim 1) 1, inner ℝ v (θ : Dim 1) ∂pi1SphereMeasure) := by
    simpa [sphereMapEquiv, R, R.inner_map_map, integral_neg] using h
  linarith

def pi1Profile {n : ℕ} (φ : Chart n → ℝ) (j : Fin 3) (q : Dim (2 * n + 1) × ℝ) : ℝ :=
  (3 / (4 * Real.pi)) * ∫ θ : sphere (0 : Dim 1) 1,
    (∫ t in 0..1, (θ : Dim 1) j *
      fderiv ℝ φ (q.1, (t * q.2) • (θ : Dim 1)) (0, (θ : Dim 1))) ∂pi1SphereMeasure

theorem ftc_sphere_value {n : ℕ} (φ : Chart n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (X : Dim (2 * n + 1)) (s : ℝ) (θ : sphere (0 : Dim 1) 1) :
    φ (X, s • (θ : Dim 1)) = φ (X, 0) + s *
      ∫ t in 0..1, fderiv ℝ φ (X, (t * s) • (θ : Dim 1)) (0, (θ : Dim 1)) := by
  have hD : ContDiff ℝ ∞ (fun q => fderiv ℝ φ q) :=
    hφ.fderiv_right (m := ∞) (by simp)
  have hp : Continuous (fun t : ℝ => (X, (t * s) • (θ : Dim 1))) := by fun_prop
  have hd : Continuous (fun t : ℝ =>
      fderiv ℝ φ (X, (t * s) • (θ : Dim 1)) (0, (θ : Dim 1))) :=
    (hD.continuous.comp hp).clm_apply continuous_const
  have hcont : ContinuousOn (fun t : ℝ => s *
      fderiv ℝ φ (X, (t * s) • (θ : Dim 1)) (0, (θ : Dim 1))) (Icc 0 1) :=
    (continuous_const.mul hd).continuousOn
  have hderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun u : ℝ => φ (X, (u * s) • (θ : Dim 1)))
        (s * fderiv ℝ φ (X, (t * s) • (θ : Dim 1)) (0, (θ : Dim 1))) (0 + t * 1) := by
    have hline : HasDerivAt (fun u : ℝ => (X, (u * s) • (θ : Dim 1)))
        (0, s • (θ : Dim 1)) (0 + t * 1) := by
      simpa using (hasDerivAt_const (0 + t * 1) X).prodMk
        (((hasDerivAt_id (0 + t * 1)).mul_const s).smul_const (θ : Dim 1))
    have hc := (hφ.differentiable (by norm_num)
      (X, ((0 + t * 1) * s) • (θ : Dim 1))).hasFDerivAt.comp_hasDerivAt _ hline
    have he : ((0 : Dim (2 * n + 1)), s • (θ : Dim 1)) =
        s • ((0 : Dim (2 * n + 1)), (θ : Dim 1)) := by ext <;> simp
    rw [he, map_smul] at hc
    simpa [Function.comp_def, smul_eq_mul] using hc
  have hftc : (∫ t in 0..1, s *
      fderiv ℝ φ (X, (t * s) • (θ : Dim 1)) (0, (θ : Dim 1))) =
      φ (X, s • (θ : Dim 1)) - φ (X, 0) := by
    have h := intervalIntegral.integral_unitInterval_deriv_eq_sub
      (f := fun u : ℝ => φ (X, (u * s) • (θ : Dim 1)))
      (f' := fun u : ℝ => s * fderiv ℝ φ (X, (u * s) • (θ : Dim 1)) (0, (θ : Dim 1)))
      (z₀ := (0 : ℝ)) (z₁ := (1 : ℝ))
      (by simpa only [zero_add, smul_eq_mul, mul_one] using hcont)
      (by intro t ht; simpa only [zero_add, smul_eq_mul, mul_one] using hderiv t ht)
    simpa only [zero_add, one_mul, mul_one, zero_mul, zero_smul, one_smul, smul_eq_mul] using h
  rw [intervalIntegral.integral_const_mul] at hftc
  linarith

theorem pi1_eq_sum_pi1Profile {n : ℕ} (φ : Chart n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : Chart n) : pi1 φ z = ∑ j : Fin 3, z.2 j * pi1Profile φ j (z.1, ‖z.2‖) := by
  have hD : ContDiff ℝ ∞ (fun q => fderiv ℝ φ q) :=
    hφ.fderiv_right (m := ∞) (by simp)
  have hA : Continuous (fun θ : sphere (0 : Dim 1) 1 =>
      ∫ t in 0..1, fderiv ℝ φ (z.1, (t * ‖z.2‖) • (θ : Dim 1)) (0, (θ : Dim 1))) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (θ : sphere (0 : Dim 1) 1) (t : ℝ) =>
        fderiv ℝ φ (z.1, (t * ‖z.2‖) • (θ : Dim 1)) (0, (θ : Dim 1))) _ 0 1
    exact (hD.continuous.comp (by fun_prop)).clm_apply (by fun_prop)
  by_cases hy : z.2 = 0
  · rw [show z = (z.1, 0) from Prod.ext rfl hy]
    simp [pi1]
  let s : ℝ := ‖z.2‖
  let v : Dim 1 := s⁻¹ • z.2
  have hs : 0 < s := norm_pos_iff.mpr hy
  have hv : s • v = z.2 := by
    dsimp [v, s]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_smul]
  have hA_s : Continuous (fun θ : sphere (0 : Dim 1) 1 =>
      ∫ t in 0..1, fderiv ℝ φ (z.1, (t * s) • (θ : Dim 1)) (0, (θ : Dim 1))) := by
    dsimp only [s]
    exact hA
  have hconst : Integrable (fun θ : sphere (0 : Dim 1) 1 =>
      inner ℝ v (θ : Dim 1) * φ (z.1, 0)) pi1SphereMeasure := by
    exact (by fun_prop : Continuous (fun θ : sphere (0 : Dim 1) 1 =>
      inner ℝ v (θ : Dim 1) * φ (z.1, 0))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hmain : Integrable (fun θ : sphere (0 : Dim 1) 1 => inner ℝ v (θ : Dim 1) *
      (s * ∫ t in 0..1, fderiv ℝ φ (z.1, (t * s) • (θ : Dim 1)) (0, (θ : Dim 1))))
      pi1SphereMeasure := by
    have hc : Continuous (fun θ : sphere (0 : Dim 1) 1 => inner ℝ v (θ : Dim 1) *
        (s * ∫ t in 0..1, fderiv ℝ φ (z.1, (t * s) • (θ : Dim 1)) (0, (θ : Dim 1)))) := by
      apply Continuous.mul (continuous_const.inner continuous_subtype_val)
      exact continuous_const.mul hA_s
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hzero : (∫ θ : sphere (0 : Dim 1) 1,
      inner ℝ v (θ : Dim 1) * φ (z.1, 0) ∂pi1SphereMeasure) = 0 := by
    rw [integral_mul_const, integral_inner_sphere_zero, zero_mul]
  have hdecomp : (3 / (4 * Real.pi)) * ∫ θ : sphere (0 : Dim 1) 1,
      inner ℝ v (θ : Dim 1) • φ (z.1, s • (θ : Dim 1)) ∂pi1SphereMeasure =
      (3 / (4 * Real.pi)) * ∫ θ : sphere (0 : Dim 1) 1, inner ℝ v (θ : Dim 1) *
        (s * ∫ t in 0..1, fderiv ℝ φ (z.1, (t * s) • (θ : Dim 1)) (0, (θ : Dim 1)))
        ∂pi1SphereMeasure := by
    calc
      _ = (3 / (4 * Real.pi)) * ∫ θ : sphere (0 : Dim 1) 1,
          (inner ℝ v (θ : Dim 1) * φ (z.1, 0) + inner ℝ v (θ : Dim 1) *
            (s * ∫ t in 0..1, fderiv ℝ φ (z.1, (t * s) • (θ : Dim 1)) (0, (θ : Dim 1))))
            ∂pi1SphereMeasure := by
          congr 1
          apply integral_congr_ae
          filter_upwards with θ
          rw [smul_eq_mul, ftc_sphere_value φ hφ z.1 s θ, mul_add]
      _ = (3 / (4 * Real.pi)) * ((∫ θ : sphere (0 : Dim 1) 1,
            inner ℝ v (θ : Dim 1) * φ (z.1, 0) ∂pi1SphereMeasure) +
          ∫ θ : sphere (0 : Dim 1) 1, inner ℝ v (θ : Dim 1) *
            (s * ∫ t in 0..1, fderiv ℝ φ (z.1, (t * s) • (θ : Dim 1)) (0, (θ : Dim 1)))
            ∂pi1SphereMeasure) := by rw [integral_add hconst (by simpa only [s] using hmain)]
      _ = _ := by rw [hzero, zero_add]
  rw [pi1, if_neg hy]
  change (3 / (4 * Real.pi)) * ∫ θ : sphere (0 : Dim 1) 1,
    inner ℝ v (θ : Dim 1) • φ (z.1, s • (θ : Dim 1)) ∂pi1SphereMeasure = _
  rw [hdecomp]
  calc
    _ = (3 / (4 * Real.pi)) * ∫ θ : sphere (0 : Dim 1) 1,
        ∑ j : Fin 3, z.2 j * ((θ : Dim 1) j *
          (∫ t in 0..1, fderiv ℝ φ (z.1, (t * s) • (θ : Dim 1)) (0, (θ : Dim 1))))
        ∂pi1SphereMeasure := by
      congr 1
      apply integral_congr_ae
      filter_upwards with θ
      have hi : inner ℝ z.2 (θ : Dim 1) = s * inner ℝ v (θ : Dim 1) := by
        rw [← hv, inner_smul_left]
        simp
      calc
        inner ℝ v (θ : Dim 1) * (s * ∫ t in 0..1,
            fderiv ℝ φ (z.1, (t * s) • (θ : Dim 1)) (0, (θ : Dim 1))) =
            inner ℝ z.2 (θ : Dim 1) * ∫ t in 0..1,
              fderiv ℝ φ (z.1, (t * s) • (θ : Dim 1)) (0, (θ : Dim 1)) := by rw [hi]; ring
        _ = (∑ j : Fin 3, z.2 j * (θ : Dim 1) j) * ∫ t in 0..1,
              fderiv ℝ φ (z.1, (t * s) • (θ : Dim 1)) (0, (θ : Dim 1)) := by
            simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
        _ = _ := by rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
    _ = (3 / (4 * Real.pi)) * ∑ j : Fin 3, ∫ θ : sphere (0 : Dim 1) 1,
        z.2 j * ((θ : Dim 1) j *
          (∫ t in 0..1, fderiv ℝ φ (z.1, (t * s) • (θ : Dim 1)) (0, (θ : Dim 1))))
        ∂pi1SphereMeasure := by
      congr 1
      apply integral_finsetSum
      intro j _
      have hc : Continuous (fun θ : sphere (0 : Dim 1) 1 => z.2 j * ((θ : Dim 1) j *
          ∫ t in 0..1, fderiv ℝ φ (z.1, (t * s) • (θ : Dim 1)) (0, (θ : Dim 1)))) := by
        have hcoord : Continuous (fun θ : sphere (0 : Dim 1) 1 => (θ : Dim 1) j) := by fun_prop
        exact continuous_const.mul (hcoord.mul hA_s)
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      calc
        (3 / (4 * Real.pi)) * ∫ θ : sphere (0 : Dim 1) 1,
            z.2 j * ((θ : Dim 1) j * (∫ t in 0..1,
              fderiv ℝ φ (z.1, (t * s) • (θ : Dim 1)) (0, (θ : Dim 1)))) ∂pi1SphereMeasure =
            z.2 j * ((3 / (4 * Real.pi)) * ∫ θ : sphere (0 : Dim 1) 1,
              (θ : Dim 1) j * (∫ t in 0..1,
                fderiv ℝ φ (z.1, (t * s) • (θ : Dim 1)) (0, (θ : Dim 1))) ∂pi1SphereMeasure) := by
              rw [integral_const_mul]
              ring
        _ = z.2 j * pi1Profile φ j (z.1, s) := by
          congr 2
          apply integral_congr_ae
          filter_upwards with θ
          rw [intervalIntegral.integral_const_mul]
        _ = _ := by rfl

def pi1ProfileIntegrand {n : ℕ} (φ : Chart n → ℝ) (j : Fin 3)
    (q : Dim (2 * n + 1) × ℝ) (θ : sphere (0 : Dim 1) 1) (t : ℝ) : ℝ :=
  (θ : Dim 1) j * fderiv ℝ φ (q.1, (t * q.2) • (θ : Dim 1)) (0, (θ : Dim 1))

def pi1ProfileIntegrandAmbient {n : ℕ} (φ : Chart n → ℝ) (j : Fin 3)
    (q : Dim (2 * n + 1) × ℝ) (x : Dim 1) (t : ℝ) : ℝ :=
  x j * fderiv ℝ φ (q.1, (t * q.2) • x) (0, x)

theorem pi1Profile_smooth {n : ℕ} (φ : Chart n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (j : Fin 3) : ContDiff ℝ ∞ (pi1Profile φ j) := by
  let μ : Measure (Dim 1) := Measure.map ((↑) : sphere (0 : Dim 1) 1 → Dim 1) pi1SphereMeasure
  let emb : MeasurableEmbedding ((↑) : sphere (0 : Dim 1) 1 → Dim 1) :=
    MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
  have hμ : μ (sphere (0 : Dim 1) 1) ≠ ⊤ := by
    dsimp only [μ]
    rw [Measure.map_apply measurable_subtype_coe isClosed_sphere.measurableSet]
    exact measure_ne_top _ _
  have hD : ContDiff ℝ ∞ (fun q => fderiv ℝ φ q) :=
    hφ.fderiv_right (m := ∞) (by simp)
  have hI : ContDiff ℝ ∞ (Function.uncurry fun
      (p : (Dim (2 * n + 1) × ℝ) × Dim 1) (t : ℝ) =>
      pi1ProfileIntegrandAmbient φ j p.1 p.2 t) := by
    have hpoint : ContDiff ℝ ∞ (fun r : ((Dim (2 * n + 1) × ℝ) × Dim 1) × ℝ =>
        (r.1.1.1, (r.2 * r.1.1.2) • r.1.2)) := by fun_prop
    have hdir : ContDiff ℝ ∞ (fun r : ((Dim (2 * n + 1) × ℝ) × Dim 1) × ℝ =>
        ((0 : Dim (2 * n + 1)), r.1.2)) := by fun_prop
    exact (by fun_prop : ContDiff ℝ ∞ (fun r : ((Dim (2 * n + 1) × ℝ) × Dim 1) × ℝ =>
      r.1.2 j)).mul ((hD.comp hpoint).clm_apply hdir)
  rw [contDiff_infty]
  intro m
  have hIm : ContDiff ℝ (m : ℕ∞ω) (Function.uncurry fun
      (p : (Dim (2 * n + 1) × ℝ) × Dim 1) (t : ℝ) =>
      pi1ProfileIntegrandAmbient φ j p.1 p.2 t) := hI.of_le (by simp)
  have hiT := ContDiff.parametric_integral (μ := volume) (n := (m : ℕ∞))
    isCompact_Icc (s₀ := Icc (0 : ℝ) 1) Subset.rfl (by simp) hIm
  have hiS := ContDiff.parametric_integral (μ := μ) (n := (m : ℕ∞))
    (f := fun (q : Dim (2 * n + 1) × ℝ) (x : Dim 1) =>
      ∫ t in Icc (0 : ℝ) 1, pi1ProfileIntegrandAmbient φ j q x t)
    (isCompact_sphere (0 : Dim 1) 1) (s₀ := sphere (0 : Dim 1) 1) Subset.rfl hμ hiT
  have heq : pi1Profile φ j = fun q : Dim (2 * n + 1) × ℝ =>
      (3 / (4 * Real.pi)) * ∫ x in sphere (0 : Dim 1) 1,
        (∫ t in Icc (0 : ℝ) 1, pi1ProfileIntegrandAmbient φ j q x t) ∂μ := by
    funext q
    dsimp only [μ]
    rw [emb.setIntegral_map]
    rw [show ((↑) : sphere (0 : Dim 1) 1 → Dim 1) ⁻¹' sphere (0 : Dim 1) 1 = univ from
      eq_univ_of_forall (fun θ => θ.property)]
    simp only [pi1Profile, setIntegral_univ, intervalIntegral.integral_of_le zero_le_one,
      restrict_Ioc_eq_restrict_Icc, pi1ProfileIntegrand, pi1ProfileIntegrandAmbient]
  rw [heq]
  exact contDiff_const.mul hiS

theorem pi1Profile_even {n : ℕ} (φ : Chart n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (j : Fin 3) (X : Dim (2 * n + 1)) (s : ℝ) :
    pi1Profile φ j (X, -s) = pi1Profile φ j (X, s) := by
  let R : Dim 1 ≃ₗᵢ[ℝ] Dim 1 := LinearIsometryEquiv.neg ℝ
  have h := (measurePreserving_sphereMapEquiv R).integral_comp
    (sphereMapEquiv R).measurableEmbedding (fun θ : sphere (0 : Dim 1) 1 =>
      (∫ t in 0..1, pi1ProfileIntegrand φ j (X, -s) θ t))
  unfold pi1Profile
  congr 1
  calc
    (∫ θ : sphere (0 : Dim 1) 1,
        (∫ t in 0..1, pi1ProfileIntegrand φ j (X, -s) θ t) ∂pi1SphereMeasure) =
      ∫ θ : sphere (0 : Dim 1) 1,
        (∫ t in 0..1, pi1ProfileIntegrand φ j (X, -s) (sphereMapEquiv R θ) t)
        ∂pi1SphereMeasure := h.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with θ
      apply intervalIntegral.integral_congr
      intro t ht
      simp [pi1ProfileIntegrand, sphereMapEquiv, R, neg_mul, map_neg]
      have hdir : ((0 : Dim (2 * n + 1)), -(θ : Dim 1)) =
          -((0 : Dim (2 * n + 1)), (θ : Dim 1)) := by ext <;> simp
      rw [hdir, map_neg]
      ring

theorem contDiff_pi1 {n : ℕ} (φ : Chart n → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (pi1 φ) := by
  have heq : pi1 φ = fun z : Chart n => ∑ j : Fin 3, z.2 j * pi1Profile φ j (z.1, ‖z.2‖) := by
    funext z
    exact pi1_eq_sum_pi1Profile φ hφ z
  rw [heq]
  apply ContDiff.sum
  intro j _
  exact (by fun_prop : ContDiff ℝ ∞ (fun z : Chart n => z.2 j)).mul
    (contDiff_evenRadial (pi1Profile φ j) (pi1Profile_smooth φ hφ j)
      (pi1Profile_even φ hφ j))

theorem integral_sq_inner_sphere_all (v : Dim 1) :
    (∫ θ : sphere (0 : Dim 1) 1, (inner ℝ v (θ : Dim 1)) ^ 2 ∂pi1SphereMeasure) =
      (4 * Real.pi / 3) * ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · simp [hv]
  let u : Dim 1 := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hvu : ‖v‖ • u = v := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
  have heq : (fun θ : sphere (0 : Dim 1) 1 => (inner ℝ v (θ : Dim 1)) ^ 2) =
      fun θ : sphere (0 : Dim 1) 1 => ‖v‖ ^ 2 * (inner ℝ u (θ : Dim 1)) ^ 2 := by
    funext θ
    conv_lhs => rw [← hvu]
    simp [inner_smul_left, mul_pow]
  rw [heq, integral_const_mul, integral_sq_inner_sphere u hu]
  ring

theorem integral_inner_inner_sphere (v w : Dim 1) :
    (∫ θ : sphere (0 : Dim 1) 1,
      inner ℝ v (θ : Dim 1) * inner ℝ w (θ : Dim 1) ∂pi1SphereMeasure) =
      (4 * Real.pi / 3) * inner ℝ v w := by
  have hint (a : Dim 1) : Integrable (fun θ : sphere (0 : Dim 1) 1 =>
      (inner ℝ a (θ : Dim 1)) ^ 2) pi1SphereMeasure := by
    exact (by fun_prop : Continuous (fun θ : sphere (0 : Dim 1) 1 =>
      (inner ℝ a (θ : Dim 1)) ^ 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hprod : Integrable (fun θ : sphere (0 : Dim 1) 1 =>
      inner ℝ v (θ : Dim 1) * inner ℝ w (θ : Dim 1)) pi1SphereMeasure := by
    exact (by fun_prop : Continuous (fun θ : sphere (0 : Dim 1) 1 =>
      inner ℝ v (θ : Dim 1) * inner ℝ w (θ : Dim 1))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hplus : (∫ θ : sphere (0 : Dim 1) 1,
      (inner ℝ (v + w) (θ : Dim 1)) ^ 2 ∂pi1SphereMeasure) =
      (∫ θ : sphere (0 : Dim 1) 1, (inner ℝ v (θ : Dim 1)) ^ 2 ∂pi1SphereMeasure) +
        2 * (∫ θ : sphere (0 : Dim 1) 1,
          inner ℝ v (θ : Dim 1) * inner ℝ w (θ : Dim 1) ∂pi1SphereMeasure) +
        ∫ θ : sphere (0 : Dim 1) 1, (inner ℝ w (θ : Dim 1)) ^ 2 ∂pi1SphereMeasure := by
    have heq : (fun θ : sphere (0 : Dim 1) 1 => (inner ℝ (v + w) (θ : Dim 1)) ^ 2) =
        fun θ : sphere (0 : Dim 1) 1 => (inner ℝ v (θ : Dim 1)) ^ 2 +
          (2 * (inner ℝ v (θ : Dim 1) * inner ℝ w (θ : Dim 1)) +
            (inner ℝ w (θ : Dim 1)) ^ 2) := by
      funext θ
      simp only [inner_add_left]
      ring
    rw [heq]
    calc
      _ = (∫ θ : sphere (0 : Dim 1) 1, (inner ℝ v (θ : Dim 1)) ^ 2 ∂pi1SphereMeasure) +
          ∫ θ : sphere (0 : Dim 1) 1,
            (2 * (inner ℝ v (θ : Dim 1) * inner ℝ w (θ : Dim 1)) +
              (inner ℝ w (θ : Dim 1)) ^ 2) ∂pi1SphereMeasure :=
        integral_add (hint v) ((hprod.const_mul 2).add (hint w))
      _ = _ := by rw [integral_add (hprod.const_mul 2) (hint w), integral_const_mul]; ring
  rw [integral_sq_inner_sphere_all, integral_sq_inner_sphere_all,
    integral_sq_inner_sphere_all] at hplus
  have hnorm := norm_add_sq_real v w
  linear_combination -hplus / 2 + (2 * Real.pi / 3) * hnorm

theorem integral_inner_mul_linear_sphere (v : Dim 1) (L : Dim 1 →L[ℝ] ℝ) :
    (∫ θ : sphere (0 : Dim 1) 1, inner ℝ v (θ : Dim 1) * L (θ : Dim 1) ∂pi1SphereMeasure) =
      (4 * Real.pi / 3) * L v := by
  let w : Dim 1 := (InnerProductSpace.toDual ℝ (Dim 1)).symm L
  have hL (x : Dim 1) : L x = inner ℝ w x := InnerProductSpace.toDual_symm_apply.symm
  simp_rw [hL]
  simpa only [real_inner_comm] using integral_inner_inner_sphere v w

theorem sum_Yk_dipole_reproducing (a b : Dim 1) :
    (∑ i : Fin 3, Yk ⟨1, i⟩ a * Yk ⟨1, i⟩ b) =
      (3 / (4 * Real.pi)) * inner ℝ a b := by
  let p : Poly3 := ∑ j : Fin 3, a j • MvPolynomial.X j
  have hp : p ∈ harmSpace 1 := by
    apply Submodule.sum_mem
    intro j _
    apply (harmSpace 1).smul_mem
    simpa using ColumnEngine.coordinate_harmonic_zero (p := 1)
      (mem_harmSpace.mpr ⟨MvPolynomial.isHomogeneous_one (Fin 3) ℝ, by simp [polyLap_apply]⟩) j
  obtain ⟨c, hc⟩ := ColumnEngine.harmonic_test_expansion hp
  have hpeval (x : Dim 1) : peval p x = inner ℝ a x := by
    simp [p, peval, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have hcont : (fun θ : sphere (0 : Dim 1) 1 => peval p θ) =
      fun θ : sphere (0 : Dim 1) 1 => ∑ i : Fin 3, c i * Yk ⟨1, i⟩ θ := by
    apply Measure.eq_of_ae_eq hc
    · exact (contDiff_peval p).continuous.comp continuous_subtype_val
    · exact continuous_finsetSum _ fun i _ => continuous_const.mul
        ((continuous_Yk _).comp continuous_subtype_val)
  have hcoeff (i : Fin 3) : c i = (4 * Real.pi / 3) * Yk ⟨1, i⟩ a := by
    have hm := integral_inner_mul_linear_sphere a (fderiv ℝ (Yk ⟨1, i⟩) 0)
    have hLi (x : Dim 1) : fderiv ℝ (Yk ⟨1, i⟩) 0 x = Yk ⟨1, i⟩ x := Yk_dipole_fderiv i x
    simp_rw [hLi] at hm
    have heq : (∫ θ : sphere (0 : Dim 1) 1,
        inner ℝ a (θ : Dim 1) * Yk ⟨1, i⟩ θ ∂sphMeasure) = c i := by
      calc
        _ = ∫ θ : sphere (0 : Dim 1) 1,
            (∑ j : Fin 3, c j * Yk ⟨1, j⟩ θ) * Yk ⟨1, i⟩ θ ∂sphMeasure := by
          apply integral_congr_ae
          filter_upwards with θ
          rw [← hpeval, congrFun hcont θ]
        _ = ∑ j : Fin 3, ∫ θ : sphere (0 : Dim 1) 1,
            (c j * Yk ⟨1, j⟩ θ) * Yk ⟨1, i⟩ θ ∂sphMeasure := by
          simp_rw [Finset.sum_mul]
          apply integral_finsetSum
          intro j _
          have hYj : Continuous (fun θ : sphere (0 : Dim 1) 1 => Yk ⟨1, j⟩ θ) :=
            (continuous_Yk _).comp continuous_subtype_val
          have hYi : Continuous (fun θ : sphere (0 : Dim 1) 1 => Yk ⟨1, i⟩ θ) :=
            (continuous_Yk _).comp continuous_subtype_val
          have hc : Continuous (fun θ : sphere (0 : Dim 1) 1 =>
              c j * Yk ⟨1, j⟩ θ * Yk ⟨1, i⟩ θ) := by fun_prop
          exact hc.integrable_of_hasCompactSupport (μ := sphMeasure)
            (HasCompactSupport.of_compactSpace _)
        _ = c i := by
          simp_rw [mul_assoc, integral_const_mul, integral_Yk_mul]
          simp
    rw [hm] at heq
    exact heq.symm
  by_cases hb : b = 0
  · subst b
    simp only [inner_zero_right, mul_zero]
    apply Finset.sum_eq_zero
    intro i _
    have hzero : Yk ⟨1, i⟩ (0 : Dim 1) = 0 := by
      simpa using sphHarm_smul 1 i 0 (0 : Dim 1)
    simp [hzero]
  let θ : sphere (0 : Dim 1) 1 := ⟨‖b‖⁻¹ • b, by
    simp [norm_smul, norm_ne_zero_iff.mpr hb]⟩
  have hbθ : ‖b‖ • (θ : Dim 1) = b := by
    change ‖b‖ • (‖b‖⁻¹ • b) = b
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hb), one_smul]
  have hpoint : inner ℝ a (θ : Dim 1) = ∑ i : Fin 3, c i * Yk ⟨1, i⟩ θ := by
    rw [← hpeval, congrFun hcont θ]
  simp_rw [hcoeff] at hpoint
  have hscaled : (∑ i : Fin 3, Yk ⟨1, i⟩ a * Yk ⟨1, i⟩ b) =
      ‖b‖ * ∑ i : Fin 3, Yk ⟨1, i⟩ a * Yk ⟨1, i⟩ θ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    conv_lhs => rw [← hbθ, Yk, sphHarm_smul]
    simp only [pow_one]
    ring
  calc
    _ = ‖b‖ * ∑ i : Fin 3, Yk ⟨1, i⟩ a * Yk ⟨1, i⟩ θ := hscaled
    _ = (3 / (4 * Real.pi)) * (‖b‖ * inner ℝ a (θ : Dim 1)) := by
      simp_rw [hpoint, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      field_simp [Real.pi_ne_zero] <;> ring
    _ = _ := by
      conv_rhs => rw [← hbθ, inner_smul_right]

theorem pi1_eq_chartPi1_of_integrable {d : ℕ} (f : Chart d → ℂ) (z : Chart d)
    (hf : Integrable (fun θ : sphere (0 : Dim 1) 1 =>
      f (z.1, ‖z.2‖ • (θ : Dim 1))) pi1SphereMeasure) :
    pi1 f z = chartPi1 f z := by
  by_cases hy : z.2 = 0
  · rw [show z = (z.1, 0) from Prod.ext rfl hy]
    simp [pi1, chartPi1, partialWave, angCoeff_dipole_zero]
  let v : Dim 1 := ‖z.2‖⁻¹ • z.2
  have hweighted (i : Fin 3) : Integrable (fun θ : sphere (0 : Dim 1) 1 =>
      Yk ⟨1, i⟩ (θ : Dim 1) • f (z.1, ‖z.2‖ • (θ : Dim 1))) pi1SphereMeasure :=
    integrable_Yk_smul ⟨1, i⟩ hf
  rw [pi1, if_neg hy]
  change (3 / (4 * Real.pi)) • ∫ θ : sphere (0 : Dim 1) 1,
    inner ℝ v (θ : Dim 1) • f (z.1, ‖z.2‖ • (θ : Dim 1)) ∂pi1SphereMeasure = _
  calc
    _ = ∫ θ : sphere (0 : Dim 1) 1, ((3 / (4 * Real.pi)) * inner ℝ v (θ : Dim 1)) •
        f (z.1, ‖z.2‖ • (θ : Dim 1)) ∂pi1SphereMeasure := by
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards with θ
      rw [smul_smul]
    _ = ∫ θ : sphere (0 : Dim 1) 1,
        (∑ i : Fin 3, Yk ⟨1, i⟩ v * Yk ⟨1, i⟩ θ) •
          f (z.1, ‖z.2‖ • (θ : Dim 1)) ∂pi1SphereMeasure := by
      apply integral_congr_ae
      filter_upwards with θ
      rw [sum_Yk_dipole_reproducing]
    _ = ∑ i : Fin 3, ∫ θ : sphere (0 : Dim 1) 1,
        (Yk ⟨1, i⟩ v * Yk ⟨1, i⟩ θ) • f (z.1, ‖z.2‖ • (θ : Dim 1))
        ∂pi1SphereMeasure := by
      simp_rw [Finset.sum_smul]
      rw [integral_finsetSum]
      intro i _
      convert (hweighted i).smul (Yk ⟨1, i⟩ v) using 1 <;>
        ext θ <;> simp [smul_smul, mul_assoc]
    _ = chartPi1 f z := by
      unfold chartPi1 partialWave angCoeff
      apply Finset.sum_congr rfl
      intro i _
      calc
        (∫ θ : sphere (0 : Dim 1) 1, (Yk ⟨1, i⟩ v * Yk ⟨1, i⟩ θ) •
            f (z.1, ‖z.2‖ • (θ : Dim 1)) ∂pi1SphereMeasure) =
          ∫ θ : sphere (0 : Dim 1) 1, Yk ⟨1, i⟩ v •
            (Yk ⟨1, i⟩ θ • f (z.1, ‖z.2‖ • (θ : Dim 1))) ∂pi1SphereMeasure := by
          apply integral_congr_ae
          filter_upwards with θ
          rw [smul_smul]
        _ = Yk ⟨1, i⟩ v • ∫ θ : sphere (0 : Dim 1) 1,
            Yk ⟨1, i⟩ θ • f (z.1, ‖z.2‖ • (θ : Dim 1)) ∂pi1SphereMeasure := by
          rw [integral_smul]
        _ = _ := rfl

theorem memLp_two_of_bounded_compact {f : Phys → ℂ} (hf : StronglyMeasurable f)
    (hc : HasCompactSupport f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    MemLp f 2 (volume : Measure Phys) :=
  hc.memLp_of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

theorem partialWave_one_conj (f : Phys → ℂ) (x : Phys) :
    partialWave 1 (fun y => conj (f y)) x = conj (partialWave 1 f x) := by
  unfold partialWave angCoeff
  simp only [RCLike.real_smul_eq_coe_mul]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  change (Yk ⟨1, i⟩ (‖x‖⁻¹ • x) : ℂ) *
      (∫ θ : sphere (0 : Dim 1) 1, (Yk ⟨1, i⟩ θ : ℂ) * conj (f (‖x‖ • (θ : Dim 1))) ∂sphMeasure) =
    (Yk ⟨1, i⟩ (‖x‖⁻¹ • x) : ℂ) *
      conj (∫ θ : sphere (0 : Dim 1) 1, (Yk ⟨1, i⟩ θ : ℂ) * f (‖x‖ • (θ : Dim 1)) ∂sphMeasure)
  congr 1
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with θ
  rw [map_mul, Complex.conj_ofReal]

theorem partialWave_one_mul_of_bounded_compact {f g : Phys → ℂ}
    (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    (hcf : HasCompactSupport f) (hcg : HasCompactSupport g)
    {Cf Cg : ℝ} (hCf : ∀ x, ‖f x‖ ≤ Cf) (hCg : ∀ x, ‖g x‖ ≤ Cg) :
    (∫ x, partialWave 1 f x * g x) = ∫ x, f x * partialWave 1 g x := by
  let fc : Phys → ℂ := fun x => conj (f x)
  have hfc : StronglyMeasurable fc :=
    ((RCLike.continuous_conj (K := ℂ)).measurable.comp hf.measurable).stronglyMeasurable
  have hcfc : HasCompactSupport fc := by
    apply HasCompactSupport.of_support_subset_isCompact hcf.isCompact
    intro x hx
    exact subset_tsupport f (by simpa [fc] using hx)
  have hCfc : ∀ x, ‖fc x‖ ≤ Cf := by simpa [fc] using hCf
  let u : Lp ℂ 2 (volume : Measure Phys) :=
    (memLp_two_of_bounded_compact hfc hcfc hCfc).toLp _
  let v : Lp ℂ 2 (volume : Measure Phys) :=
    (memLp_two_of_bounded_compact hg hcg hCg).toLp _
  have h := inner_angularProj_left 1 u v
  rw [L2.inner_def, L2.inner_def] at h
  have huf : (u : Phys → ℂ) =ᵐ[volume] fc := (memLp_two_of_bounded_compact hfc hcfc hCfc).coeFn_toLp
  have hvg : (v : Phys → ℂ) =ᵐ[volume] g := (memLp_two_of_bounded_compact hg hcg hCg).coeFn_toLp
  have hu : angularProj 1 u =ᵐ[volume] partialWave 1 fc :=
    (coeFn_angularProj 1 u).trans (partialWave_congr_ae 1 huf)
  have hv : angularProj 1 v =ᵐ[volume] partialWave 1 g :=
    (coeFn_angularProj 1 v).trans (partialWave_congr_ae 1 hvg)
  calc
    (∫ x, partialWave 1 f x * g x) = ∫ x, conj (partialWave 1 fc x) * v x := by
      apply integral_congr_ae
      filter_upwards [hvg] with x hvx
      rw [hvx, ← partialWave_one_conj fc]
      simp [fc]
    _ = ⟪angularProj 1 u, v⟫_ℂ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hu] with x hux
      rw [hux]
      simp only [RCLike.inner_apply, mul_comm]
    _ = ⟪u, angularProj 1 v⟫_ℂ := h
    _ = ∫ x, conj (u x) * partialWave 1 g x := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hv] with x hvx
      rw [hvx]
      simp only [RCLike.inner_apply, mul_comm]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [huf] with x hux
      rw [hux]
      simp [fc]

theorem exists_dipole_harmonic_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ i : Fin 3, ∀ x : Phys, ‖x‖ ≤ 1 →
    |Yk ⟨1, i⟩ x| ≤ B := by
  have h : ∀ i : Fin 3, ∃ B, ∀ x ∈ closedBall (0 : Phys) 1, ‖Yk ⟨1, i⟩ x‖ ≤ B := fun i =>
    (isCompact_closedBall (0 : Phys) 1).exists_bound_of_continuousOn
      (continuous_Yk ⟨1, i⟩).continuousOn
  choose B hB using h
  refine ⟨∑ i, |B i|, by positivity, fun i x hx => ?_⟩
  have := hB i x (mem_closedBall_zero_iff.mpr hx)
  rw [Real.norm_eq_abs] at this
  exact this.trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |B j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)))

def partialWaveOneConst : ℝ :=
  3 * (Classical.choose exists_dipole_harmonic_bound) ^ 2 * sphMeasure.real univ

theorem partialWaveOneConst_nonneg : 0 ≤ partialWaveOneConst := by
  unfold partialWaveOneConst
  have := (Classical.choose_spec exists_dipole_harmonic_bound).1
  positivity

theorem partialWave_one_norm_le_bound (f : Phys → ℂ) (x : Phys) {B : ℝ}
    (hB : ∀ θ : sphere (0 : Phys) 1, ‖f (‖x‖ • (θ : Phys))‖ ≤ B) :
    ‖partialWave 1 f x‖ ≤ partialWaveOneConst * B := by
  obtain ⟨hB0, hBound⟩ := Classical.choose_spec exists_dipole_harmonic_bound
  set C := Classical.choose exists_dipole_harmonic_bound
  have hB0' : 0 ≤ B := by
    let θ₀ : sphere (0 : Phys) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    exact (norm_nonneg _).trans (hB θ₀)
  have hcoef (i : Fin 3) : ‖angCoeff ⟨1, i⟩ f ‖x‖‖ ≤ C * B * sphMeasure.real univ := by
    unfold angCoeff
    refine norm_integral_le_of_norm_le_const (ae_of_all _ fun θ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hBound i θ (by simp [norm_eq_of_mem_sphere θ])) (hB θ)
      (norm_nonneg _) hB0
  have hunit : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm]
    by_cases hx : x = 0
    · simp [hx]
    · rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  unfold partialWave
  calc
    _ ≤ ∑ i : Fin (2 * 1 + 1), ‖Yk ⟨1, i⟩ (‖x‖⁻¹ • x) • angCoeff ⟨1, i⟩ f ‖x‖‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : Fin (2 * 1 + 1), C * (C * B * sphMeasure.real univ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hBound i _ hunit) (hcoef i) (norm_nonneg _) hB0
    _ = partialWaveOneConst * B := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        partialWaveOneConst]
      push_cast
      ring

theorem partialWave_one_eq_zero_of_outside_closedBall {f : Phys → ℂ} {R : ℝ}
    (hf : ∀ x, R < ‖x‖ → f x = 0) {x : Phys} (hx : R < ‖x‖) : partialWave 1 f x = 0 := by
  unfold partialWave angCoeff
  apply Finset.sum_eq_zero
  intro i _
  have hint : (∫ θ : sphere (0 : Phys) 1,
      Yk ⟨1, i⟩ θ • f (‖x‖ • (θ : Phys)) ∂sphMeasure) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with θ
    have hn : ‖‖x‖ • (θ : Phys)‖ = ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), norm_eq_of_mem_sphere θ, mul_one]
    have hzero : f (‖x‖ • (θ : Phys)) = 0 := hf _ (by rwa [hn])
    simp [hzero]
  rw [hint, smul_zero]

theorem integral_norm_partialWave_one_le_of_bounded_compact {f : Phys → ℂ}
    (hf : StronglyMeasurable f) (hcf : HasCompactSupport f)
    (hfi : Integrable f) {C : ℝ} (hCf : ∀ x, ‖f x‖ ≤ C)
    (hR : Function.support f ⊆ closedBall (0 : Phys) R) :
    (∫ x, ‖partialWave 1 f x‖) ≤ partialWaveOneConst * ∫ x, ‖f x‖ := by
  let P : Phys → ℂ := partialWave 1 f
  have hP : StronglyMeasurable P := stronglyMeasurable_partialWave 1 hf
  have hPzero (x : Phys) (hx : R < ‖x‖) : P x = 0 :=
    partialWave_one_eq_zero_of_outside_closedBall (fun y hy =>
      Function.notMem_support.mp (fun hmem => (not_le.mpr hy) (by simpa using hR hmem))) hx
  let η : Phys → ℂ := fun x => if P x = 0 then 0 else conj (P x) / ‖P x‖
  have hη : StronglyMeasurable η := by
    apply StronglyMeasurable.ite (hP.measurable (measurableSet_singleton 0)) stronglyMeasurable_const
    fun_prop
  have hηnorm (x : Phys) : ‖η x‖ ≤ 1 := by
    by_cases hx : P x = 0
    · simp [η, hx]
    · simp [η, hx, norm_div, norm_ne_zero_iff.mpr hx]
  have hPsupp : Function.support P ⊆ closedBall (0 : Phys) R := by
    intro x hx
    by_contra hout
    have hxR : R < ‖x‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hout
    exact hx (hPzero x hxR)
  have hcη : HasCompactSupport η := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Phys) R)
    intro x hx
    apply hPsupp
    by_contra hzero
    apply hx
    simp [η, Function.notMem_support.mp hzero]
  have hPη (x : Phys) : P x * η x = (‖P x‖ : ℂ) := by
    by_cases hx : P x = 0
    · simp [η, hx]
    · simp only [η, hx, ↓reduceIte]
      rw [← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      norm_cast
      field_simp
  have hηint : Integrable η :=
    memLp_one_iff_integrable.mp (hcη.memLp_of_bound hη.aestronglyMeasurable 1
      (ae_of_all _ hηnorm))
  have hpair := partialWave_one_mul_of_bounded_compact hf hη hcf hcη hCf hηnorm
  have hcomp : (∫ x, P x * η x) = (∫ x, ‖P x‖ : ℝ) := by
    calc
      _ = ∫ x, (‖P x‖ : ℂ) := by
        apply integral_congr_ae
        filter_upwards with x
        exact hPη x
      _ = _ := integral_ofReal
  have hreal : (∫ x, ‖P x‖) = ‖∫ x, f x * partialWave 1 η x‖ := by
    rw [← hpair, hcomp, Complex.norm_real, Real.norm_of_nonneg]
    exact integral_nonneg (fun x => norm_nonneg _)
  rw [hreal]
  have hPηbound (x : Phys) : ‖partialWave 1 η x‖ ≤ partialWaveOneConst := by
    simpa using partialWave_one_norm_le_bound η x (fun _ => hηnorm _)
  have hPηm : StronglyMeasurable (partialWave 1 η) := stronglyMeasurable_partialWave 1 hη
  have hprod : Integrable (fun x => f x * partialWave 1 η x) := by
    convert hfi.bdd_smul partialWaveOneConst hPηm.aestronglyMeasurable
      (ae_of_all _ hPηbound) using 1 <;>
      ext x <;> simp [RCLike.real_smul_eq_coe_mul, mul_comm]
  calc
    _ ≤ ∫ x, ‖f x * partialWave 1 η x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, partialWaveOneConst * ‖f x‖ := by
      apply integral_mono_ae hprod.norm (hfi.norm.const_mul partialWaveOneConst)
      filter_upwards with x
      rw [norm_mul]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left (hPηbound x) (norm_nonneg (f x))
    _ = _ := integral_const_mul _ _

theorem ae_integrable_sphere_of_integrable {f : Phys → ℂ} (hf : StronglyMeasurable f)
    (hfi : Integrable f) : ∀ᵐ x : Phys, Integrable (fun θ : sphere (0 : Phys) 1 =>
      f (‖x‖ • (θ : Phys))) sphMeasure := by
  have hG : Measurable (fun x => ‖f x‖ₑ) := hf.eNorm
  have hfin := hfi.hasFiniteIntegral
  change (∫⁻ x, ‖f x‖ₑ) < ⊤ at hfin
  rw [lintegral_polar_radial hG] at hfin
  have hmeas : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ 2) *
      ∫⁻ θ : sphere (0 : Phys) 1, ‖f (r • (θ : Phys))‖ₑ ∂sphMeasure) :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)).mul
      ((hG.comp measurable_smul_sphere).lintegral_prod_right')
  have hr : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      (∫⁻ θ : sphere (0 : Phys) 1, ‖f (r • (θ : Phys))‖ₑ ∂sphMeasure) < ⊤ := by
    filter_upwards [ae_lt_top' hmeas.aemeasurable hfin.ne, ae_restrict_mem measurableSet_Ioi]
      with r hr hr0
    rcases ENNReal.mul_lt_top_iff.mp hr with h | hzero | hzero
    · exact h.2
    · have hp : ENNReal.ofReal (r ^ 2) ≠ 0 :=
        ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hr0 2))
      exact (hp hzero).elim
    · simp [hzero]
  have hr' := ae_of_ae_radius hr
  filter_upwards [hr'] with x hx
  exact ⟨(hf.comp_measurable (measurable_subtype_coe.const_smul ‖x‖)).aestronglyMeasurable, hx⟩

theorem partialWave_sub_of_integrable {f g : Phys → ℂ} {x : Phys}
    (hf : Integrable (fun θ : sphere (0 : Phys) 1 => f (‖x‖ • (θ : Phys))) sphMeasure)
    (hg : Integrable (fun θ : sphere (0 : Phys) 1 => g (‖x‖ • (θ : Phys))) sphMeasure) :
    partialWave 1 (fun y => f y - g y) x = partialWave 1 f x - partialWave 1 g x := by
  have hneg : angCoeff ⟨1, 0⟩ (fun y => -g y) ‖x‖ = -angCoeff ⟨1, 0⟩ g ‖x‖ := by
    unfold angCoeff
    simp_rw [smul_neg, integral_neg]
  have hsub : (fun y => f y - g y) = (fun y => f y + -g y) := by funext y; rw [sub_eq_add_neg]
  rw [hsub]
  unfold partialWave
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hneg' : angCoeff ⟨1, i⟩ (fun y => -g y) ‖x‖ = -angCoeff ⟨1, i⟩ g ‖x‖ := by
    unfold angCoeff
    simp_rw [smul_neg, integral_neg]
  rw [angCoeff_add _ hf hg.neg, hneg']
  module

theorem integrable_partialWave_one_and_norm_le {f : Phys → ℂ} {R : ℝ}
    (hf : StronglyMeasurable f) (hfi : Integrable f)
    (hR : Function.support f ⊆ closedBall (0 : Phys) R) :
    Integrable (partialWave 1 f) ∧
      (∫ x, ‖partialWave 1 f x‖) ≤ partialWaveOneConst * ∫ x, ‖f x‖ := by
  let F : ℕ → Phys → ℂ := fun n => truncateToEnvelope f (fun _ => (n : ℝ))
  have hFm (n : ℕ) : StronglyMeasurable (F n) := by
    exact (Measurable.ite (measurableSet_le hf.norm.measurable measurable_const)
      hf.measurable measurable_const).stronglyMeasurable
  have hFsupp (n : ℕ) : Function.support (F n) ⊆ closedBall (0 : Phys) R := by
    intro x hx
    apply hR
    by_contra hzero
    apply hx
    have hfx : f x = 0 := Function.notMem_support.mp hzero
    simp [F, truncateToEnvelope, hfx]
  have hFint (n : ℕ) : Integrable (F n) := by
    apply hfi.norm.mono' (hFm n).aestronglyMeasurable
    filter_upwards with x
    by_cases hx : ‖f x‖ ≤ (n : ℝ)
    · simp [F, truncateToEnvelope, hx]
    · simp [F, truncateToEnvelope, hx, norm_nonneg]
  have hFpoint (x : Phys) : Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
    obtain ⟨N, hN⟩ := exists_nat_ge ‖f x‖
    apply tendsto_atTop_of_eventually_const
    intro n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    simp [F, truncateToEnvelope, hN.trans hn']
  have hFsphere : ∀ᵐ x : Phys, ∀ n : ℕ, Integrable (fun θ : sphere (0 : Phys) 1 =>
      F n (‖x‖ • (θ : Phys))) sphMeasure := by
    filter_upwards [ae_integrable_sphere_of_integrable hf hfi] with x hx
    intro n
    apply hx.norm.mono'
      ((hFm n).comp_measurable (measurable_subtype_coe.const_smul ‖x‖)).aestronglyMeasurable
    filter_upwards with θ
    by_cases h : ‖f (‖x‖ • (θ : Phys))‖ ≤ (n : ℝ)
    · simp [F, truncateToEnvelope, h]
    · simp [F, truncateToEnvelope, h, norm_nonneg]
  have hlimP : ∀ᵐ x : Phys, Tendsto (fun n => partialWave 1 (F n) x) atTop
      (𝓝 (partialWave 1 f x)) := by
    filter_upwards [ae_integrable_sphere_of_integrable hf hfi, hFsphere] with x hx hxF
    unfold partialWave
    apply tendsto_finsetSum
    intro i _
    apply Tendsto.const_smul
    unfold angCoeff
    let C : ℝ := |Classical.choose (exists_bound_Yk ⟨1, i⟩)|
    apply tendsto_integral_of_dominated_convergence (fun θ : sphere (0 : Phys) 1 =>
      C * ‖f (‖x‖ • (θ : Phys))‖)
    · intro n
      exact (integrable_Yk_smul ⟨1, i⟩ (hxF n)).aestronglyMeasurable
    · exact hx.norm.const_mul C
    · intro n
      filter_upwards with θ
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ((Classical.choose_spec (exists_bound_Yk ⟨1, i⟩) θ).trans
        (le_abs_self _)) (by
          by_cases h : ‖f (‖x‖ • (θ : Phys))‖ ≤ (n : ℝ)
          · simp [F, truncateToEnvelope, h]
          · simp [F, truncateToEnvelope, h, norm_nonneg]) (norm_nonneg _) (abs_nonneg _)
    · filter_upwards with θ
      exact (hFpoint _).const_smul (Yk ⟨1, i⟩ θ)
  have hbound (n : ℕ) : Integrable (partialWave 1 (F n)) ∧
      (∫ x, ‖partialWave 1 (F n) x‖) ≤ partialWaveOneConst * ∫ x, ‖f x‖ := by
    have hfc : HasCompactSupport (F n) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Phys) R) (hFsupp n)
    have hbound' := integral_norm_partialWave_one_le_of_bounded_compact (hFm n) hfc (hFint n)
      (fun x => norm_truncateToEnvelope_le (fun _ => Nat.cast_nonneg n) x) (hFsupp n)
    have hle : (∫ x, ‖F n x‖) ≤ ∫ x, ‖f x‖ := by
      apply integral_mono_ae (hFint n).norm hfi.norm
      filter_upwards with x
      by_cases h : ‖f x‖ ≤ (n : ℝ)
      · simp [F, truncateToEnvelope, h]
      · simp [F, truncateToEnvelope, h, norm_nonneg]
    have hreal := hbound'.trans (mul_le_mul_of_nonneg_left hle partialWaveOneConst_nonneg)
    have hPm : StronglyMeasurable (partialWave 1 (F n)) := stronglyMeasurable_partialWave 1 (hFm n)
    have hPsupp : Function.support (partialWave 1 (F n)) ⊆ closedBall (0 : Phys) R := by
      intro x hx
      by_contra hout
      have hxR : R < ‖x‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hout
      apply hx
      apply partialWave_one_eq_zero_of_outside_closedBall (f := F n) _ hxR
      intro y hy
      exact Function.notMem_support.mp (fun hmem => (not_le.mpr hy) (by simpa using hFsupp n hmem))
    have hPbound (x : Phys) : ‖partialWave 1 (F n) x‖ ≤ partialWaveOneConst * n := by
      apply partialWave_one_norm_le_bound
      intro θ
      exact norm_truncateToEnvelope_le (fun _ => Nat.cast_nonneg n) _
    have hPc : HasCompactSupport (partialWave 1 (F n)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Phys) R) hPsupp
    have hPi : Integrable (partialWave 1 (F n)) :=
      memLp_one_iff_integrable.mp (hPc.memLp_of_bound hPm.aestronglyMeasurable
        (partialWaveOneConst * n) (ae_of_all _ hPbound))
    refine ⟨hPi, hreal⟩
  have hleENN (n : ℕ) : (∫⁻ x, ‖partialWave 1 (F n) x‖ₑ) ≤
      ENNReal.ofReal partialWaveOneConst * ∫⁻ x, ‖f x‖ₑ := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hbound n).1,
      ← ofReal_integral_norm_eq_lintegral_eNorm hfi,
      ← ENNReal.ofReal_mul partialWaveOneConst_nonneg]
    exact ENNReal.ofReal_le_ofReal (hbound n).2
  have hle : (∫⁻ x, ‖partialWave 1 f x‖ₑ) ≤
      ENNReal.ofReal partialWaveOneConst * ∫⁻ x, ‖f x‖ₑ := by
    calc
      _ = ∫⁻ x, liminf (fun n => ‖partialWave 1 (F n) x‖ₑ) atTop :=
        lintegral_congr_ae (hlimP.mono fun x hx => hx.eNorm.liminf_eq.symm)
      _ ≤ liminf (fun n => ∫⁻ x, ‖partialWave 1 (F n) x‖ₑ) atTop :=
        MeasureTheory.lintegral_liminf_le'
          (fun n => (stronglyMeasurable_partialWave 1 (hFm n)).aemeasurable.eNorm)
      _ ≤ _ := liminf_le_of_frequently_le' (.of_forall hleENN)
  have hnormInt : Integrable (fun x => ‖partialWave 1 f x‖) := by
    refine ⟨(stronglyMeasurable_partialWave 1 hf).norm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    simpa only [eNorm_norm] using
      hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfi.hasFiniteIntegral)
  have hInt : Integrable (partialWave 1 f) :=
    (integrable_norm_iff (stronglyMeasurable_partialWave 1 hf).aestronglyMeasurable).mp hnormInt
  refine ⟨hInt, ?_⟩
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hInt,
    ← ofReal_integral_norm_eq_lintegral_eNorm hfi,
    ← ENNReal.ofReal_mul partialWaveOneConst_nonneg] at hle
  exact ENNReal.ofReal_le_ofReal_iff (mul_nonneg partialWaveOneConst_nonneg
    (integral_nonneg (fun x => norm_nonneg _))) |>.mp hle

theorem stronglyMeasurable_chartAngCoeff {d : ℕ} (k : SphIdx) {u : Chart d → ℂ}
    (hu : StronglyMeasurable u) : StronglyMeasurable (fun z : Chart d =>
      angCoeff k (fun y => u (z.1, y)) ‖z.2‖) := by
  have hF : StronglyMeasurable fun p : Chart d × sphere (0 : Phys) 1 =>
      Yk k p.2 • u (p.1.1, ‖p.1.2‖ • (p.2 : Phys)) :=
    (((continuous_Yk k).comp (continuous_subtype_val.comp continuous_snd)).stronglyMeasurable).smul
      (hu.comp_measurable (by fun_prop))
  exact hF.integral_prod_right'

theorem stronglyMeasurable_chartPi1 {d : ℕ} {u : Chart d → ℂ} (hu : StronglyMeasurable u) :
    StronglyMeasurable (chartPi1 u) := by
  unfold chartPi1 partialWave
  refine Finset.stronglyMeasurable_fun_sum _ fun i _ => ?_
  exact (((continuous_Yk _).measurable.comp
    (measurable_unitDir.comp measurable_snd)).stronglyMeasurable).smul
    (stronglyMeasurable_chartAngCoeff _ hu)

theorem chartPi1_congr_of_eqOn_closedBall {d : ℕ} {R : ℝ} {f g : Chart d → ℂ} {z : Chart d}
    (h : EqOn f g (closedBall (0 : Chart d) R)) (hz : z ∈ closedBall (0 : Chart d) R) :
    chartPi1 f z = chartPi1 g z := by
  unfold chartPi1 partialWave angCoeff
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply integral_congr_ae
  filter_upwards with θ
  have hn : ‖((z.1, ‖z.2‖ • (θ : Phys)) : Chart d)‖ = ‖z‖ := by
    rw [Prod.norm_def, Prod.norm_def]
    simp only [norm_smul, norm_norm, norm_eq_of_mem_sphere θ, mul_one]
  have hmem : ((z.1, ‖z.2‖ • (θ : Phys)) : Chart d) ∈ closedBall (0 : Chart d) R := by
    rw [mem_closedBall, dist_zero_right, hn]
    exact mem_closedBall_zero_iff.mp hz
  simp [h hmem]

theorem integrable_chartPi1_of_compact {d : ℕ} {R : ℝ} {f : Chart d → ℂ}
    (hf : StronglyMeasurable f) (hfi : Integrable f)
    (hR : Function.support f ⊆ closedBall (0 : Chart d) R) : Integrable (chartPi1 f) := by
  have hPm := stronglyMeasurable_chartPi1 hf
  rw [MeasureTheory.Measure.volume_eq_prod] at hfi ⊢
  apply (integrable_prod_iff hPm.aestronglyMeasurable).mpr
  have hslice (X : Dim (2 * d + 1)) : Function.support (fun y => f (X, y)) ⊆
      closedBall (0 : Phys) R := by
    intro y hy
    have hz := hR hy
    rw [mem_closedBall, dist_zero_right, Prod.norm_def] at hz
    exact mem_closedBall_zero_iff.mpr ((le_max_right _ _).trans hz)
  have hsmooth (X : Dim (2 * d + 1)) : StronglyMeasurable (fun y => f (X, y)) :=
    hf.comp_measurable (measurable_const.prodMk measurable_id)
  constructor
  · filter_upwards [hfi.prod_right_ae] with X hX
    exact (integrable_partialWave_one_and_norm_le (hsmooth X) hX (hslice X)).1
  · have hPmNorm : AEStronglyMeasurable (fun X : Dim (2 * d + 1) =>
        ∫ y : Phys, ‖chartPi1 f (X, y)‖) (volume : Measure (Dim (2 * d + 1))) :=
      hPm.norm.integral_prod_right'.aestronglyMeasurable
    exact Integrable.mono' (f := fun X : Dim (2 * d + 1) => ∫ y : Phys, ‖chartPi1 f (X, y)‖)
      (g := fun X : Dim (2 * d + 1) => partialWaveOneConst * ∫ y : Phys, ‖f (X, y)‖)
      (hfi.integral_norm_prod_left.const_mul partialWaveOneConst) hPmNorm (by
        filter_upwards [hfi.prod_right_ae] with X hX
        simpa only [chartPi1, Real.norm_of_nonneg (integral_nonneg (fun y => norm_nonneg _))] using
          (integrable_partialWave_one_and_norm_le (hsmooth X) hX (hslice X)).2)

end ThermalCrystals.Ground
