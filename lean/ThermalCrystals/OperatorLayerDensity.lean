import ThermalCrystals.OperatorLayerMajorization
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter Set Topology Complex InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals.DensityMatrix
local instance densityOperatorNormedGroup : NormedAddCommGroup (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance densityOperatorNormedSpace : NormedSpace ℂ (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) :=
  ContinuousLinearMap.toNormedSpace

/-- Multiplication by an essentially bounded complex cell function on L². -/
def multiplication (f : Lp ℂ ∞ μcell) : Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μcell ∞ 2 2 f

lemma multiplication_coe (f : Lp ℂ ∞ μcell) (u : Lp ℂ 2 μcell) :
    multiplication f u =ᵐ[μcell] fun x => f x * u x :=
  (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) f u

lemma multiplication_norm_le (f : Lp ℂ ∞ μcell) : ‖multiplication f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun u => ?_)
  exact ((ContinuousLinearMap.mul ℂ ℂ).norm_holder_apply_apply_le f u).trans (by
    rw [ContinuousLinearMap.opNorm_mul]
    ring_nf
    exact le_rfl)

lemma density_eq_tsum (γ : DensityMatrix) (x : Cell) :
    γ.density x = ∑' i, γ.n i * ‖γ.φ i x‖ ^ 2 := by
  unfold density densityENN
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  exact tsum_congr (fun i => ENNReal.toReal_ofReal (mul_nonneg (γ.occ_nonneg i) (sq_nonneg _)))

lemma density_series_summable_ae (γ : DensityMatrix) :
    ∀ᵐ x ∂μcell, Summable (fun i => γ.n i * ‖γ.φ i x‖ ^ 2) := by
  filter_upwards [γ.densityENN_lt_top_ae] with x hx
  exact OperatorLayerMajorization.summable_of_ofReal_tsum_lt_top
    (fun i => mul_nonneg (γ.occ_nonneg i) (sq_nonneg _)) hx

lemma multiplication_quadratic (γ : DensityMatrix) (i : ℕ) (f : Lp ℂ ∞ μcell) :
    inner ℂ (γ.vector i) (multiplication f (γ.vector i)) =
      ∫ x, f x * ((‖γ.φ i x‖ ^ 2 : ℝ) : ℂ) ∂μcell := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiplication_coe f (γ.vector i), (γ.memL2 i).coeFn_toLp] with x hm hφ
  rw [RCLike.inner_apply']
  change (γ.vector i) x = γ.φ i x at hφ
  rw [hm, hφ]
  rw [← mul_assoc, mul_comm (starRingEnd ℂ (γ.φ i x)) (f x), mul_assoc, Complex.conj_mul']
  norm_cast

lemma bounded_function_ae_norm (f : Lp ℂ ∞ μcell) : ∀ᵐ x ∂μcell, ‖f x‖ ≤ ‖f‖ := by
  filter_upwards [ae_le_eLpNormEssSup (f := (f : Cell → ℂ)) (μ := μcell)] with x hx
  have h := ENNReal.toReal_mono (Lp.eLpNorm_lt_top f).ne (hx.trans eLpNormEssSup_le_eLpNorm_top)
  simpa only [Lp.norm_def, toReal_eNorm] using h

lemma tested_orbital_integrable (γ : DensityMatrix) (i : ℕ) (f : Lp ℂ ∞ μcell) :
    Integrable (fun x => f x * ((γ.n i * ‖γ.φ i x‖ ^ 2 : ℝ) : ℂ)) μcell :=
  ((γ.orbital_integrable_norm_sq i).const_mul (γ.n i)).ofReal.bdd_mul
    (Lp.aestronglyMeasurable f) (bounded_function_ae_norm f)

lemma tested_orbital_norm_bound (γ : DensityMatrix) (i : ℕ) (f : Lp ℂ ∞ μcell) :
    (∫ x, ‖f x * ((γ.n i * ‖γ.φ i x‖ ^ 2 : ℝ) : ℂ)‖ ∂μcell) ≤ ‖f‖ * γ.n i := by
  calc
    _ ≤ ∫ x, (‖f‖ * γ.n i) * ‖γ.φ i x‖ ^ 2 ∂μcell := by
      apply integral_mono_ae (γ.tested_orbital_integrable i f).norm
        ((γ.orbital_integrable_norm_sq i).const_mul _)
      filter_upwards [bounded_function_ae_norm f] with x hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (γ.occ_nonneg i) (sq_nonneg _))]
      exact (mul_le_mul_of_nonneg_right hx (mul_nonneg (γ.occ_nonneg i) (sq_nonneg _))).trans_eq (by ring)
    _ = _ := by rw [integral_const_mul, γ.orbital_integral_norm_sq, mul_one]

/-- Bounded multiplication identifies the trace pairing with integration against the density. -/
theorem traceFunctional_multiplication (γ : DensityMatrix) (f : Lp ℂ ∞ μcell) :
    γ.traceFunctional (multiplication f) = ∫ x, f x * (γ.density x : ℂ) ∂μcell := by
  have hnorm : Summable (fun i => ∫ x, ‖f x * ((γ.n i * ‖γ.φ i x‖ ^ 2 : ℝ) : ℂ)‖ ∂μcell) :=
    Summable.of_nonneg_of_le (fun i => integral_nonneg fun x => norm_nonneg _)
      (γ.tested_orbital_norm_bound · f) (γ.trace_summable.mul_left ‖f‖)
  rw [γ.traceFunctional_apply]
  calc
    _ = ∑' i, ∫ x, f x * ((γ.n i * ‖γ.φ i x‖ ^ 2 : ℝ) : ℂ) ∂μcell := by
      apply tsum_congr
      intro i
      rw [γ.multiplication_quadratic i f, ← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by push_cast; ring
    _ = ∫ x, ∑' i, f x * ((γ.n i * ‖γ.φ i x‖ ^ 2 : ℝ) : ℂ) ∂μcell :=
      integral_tsum_of_summable_integral_norm (γ.tested_orbital_integrable · f) hnorm
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        dsimp only
        rw [γ.density_eq_tsum, Complex.ofReal_tsum, tsum_mul_left]

/-- Trace norm controls every essentially bounded density test. -/
theorem density_test_difference_le (γ η : DensityMatrix) (f : Lp ℂ ∞ μcell) :
    ‖(∫ x, f x * (γ.density x : ℂ) ∂μcell) -
      (∫ x, f x * (η.density x : ℂ) ∂μcell)‖ ≤ γ.traceDistance η * ‖f‖ := by
  rw [← γ.traceFunctional_multiplication, ← η.traceFunctional_multiplication]
  exact (γ.traceFunctional_difference_le η (multiplication f)).trans
    (mul_le_mul_of_nonneg_left (multiplication_norm_le f) (γ.traceDistance_nonneg η))

/-- Density is continuous in trace norm when tested against any essentially bounded function. -/
theorem density_test_tendsto {γ : ℕ → DensityMatrix} {η : DensityMatrix}
    (hγ : Tendsto (fun j => (γ j).traceFunctional) atTop (𝓝 η.traceFunctional))
    (f : Lp ℂ ∞ μcell) : Tendsto
      (fun j => ∫ x, f x * ((γ j).density x : ℂ) ∂μcell) atTop
      (𝓝 (∫ x, f x * (η.density x : ℂ) ∂μcell)) := by
  simp_rw [← traceFunctional_multiplication]
  exact ((ContinuousLinearMap.apply ℂ ℂ (multiplication f)).continuous.tendsto _).comp hγ

end ThermalCrystals.DensityMatrix
