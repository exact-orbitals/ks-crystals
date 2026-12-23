module

public import ThermalCrystals.Ground.AxisBootstrapWeakPoisson

/-! Exact normalized rescaling of the weak equation on expanding physical charts. -/

@[expose] public noncomputable section
open MeasureTheory Metric Set
open scoped ContDiff Pointwise
namespace ThermalCrystals.Ground.AxisBootstrap

/-- The weak identity survives dilation on an arbitrary ball and division by
the blow-up normalization. The chart Jacobian cancels: the source acquires
exactly two powers of the spatial scale. -/
theorem WeakPoissonOn.rescale_normalized_ball {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u f : Chart d → E}
    {R t c : ℝ} (ht : 0 < t) (hpde : WeakPoissonOn (ball 0 (t*R)) u f) :
    WeakPoissonOn (ball 0 R) (fun z => c⁻¹ • u (t • z))
      (fun z => (t^2*c⁻¹) • f (t • z)) := by
  intro φ hφ hφc hs
  let e : Chart d ≃ₜ Chart d := Homeomorph.smulOfNeZero t⁻¹ (inv_ne_zero ht.ne')
  let ψ : Chart d → ℝ := φ ∘ e
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_id.const_smul t⁻¹)
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph e
  have hψs : tsupport ψ ⊆ ball 0 (t*R) := by
    rw [show ψ = φ ∘ e from rfl, tsupport_comp_eq_preimage φ e]
    intro x hx
    have H : t⁻¹ • x ∈ ball 0 R := hs hx
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
      inv_mul_eq_div, div_lt_iff₀ ht] at H
    simpa only [mem_ball_zero_iff, mul_comm t R] using H
  have H := hpde ψ hψ hψc hψs
  have lap (z : Chart d) : laplacian ψ z = (t⁻¹)^2*laplacian φ (t⁻¹•z) := by
    change laplacian (fun x : Chart d => φ (t⁻¹•x)) z = _
    simpa only [zero_add, one_mul] using
      affine_laplacian hφ 1 t⁻¹ 0 z
  simp only [lap, mul_smul, integral_smul] at H
  have ht' : t⁻¹*t = 1 := inv_mul_cancel₀ ht.ne'
  let : (volume : Measure (Chart d)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  have pull (g : Chart d → ℝ) (v : Chart d → E) :
      (∫ z in ball (0 : Chart d) R, g z • v (t•z)) =
      (t^(dimension d))⁻¹ • (∫ z in ball (0 : Chart d) (t*R), g (t⁻¹•z) • v z) := by
    have key := Measure.setIntegral_comp_smul_of_pos volume
      (fun z => g (t⁻¹•z) • v z) (ball (0 : Chart d) R) ht
    rw [_root_.smul_ball ht.ne', Real.norm_of_nonneg ht.le, smul_zero,
      show Module.finrank ℝ (Chart d) = dimension d by simp [Chart, Dim, dimension]] at key
    simpa only [smul_smul, ht', one_smul] using key
  have hscaled := congrArg (fun v : E => (t^(dimension d))⁻¹ • v) H
  change (t^(dimension d))⁻¹ • ((t⁻¹)^2 • _) =
    (t^(dimension d))⁻¹ • ((-2:ℝ) • _) at hscaled
  rw [smul_comm (t^(dimension d))⁻¹ ((t⁻¹)^2), smul_comm (t^(dimension d))⁻¹ (-2:ℝ),
    ← pull (laplacian φ) u] at hscaled
  change (t⁻¹)^2 • _ = (-2:ℝ) • ((t^(dimension d))⁻¹ •
    ∫ z in ball 0 (t*R), φ (t⁻¹•z) • f z) at hscaled
  rw [← pull φ f] at hscaled
  have bare := congrArg (fun v : E => t^2 • v) hscaled
  simp only [smul_smul, ← mul_pow, mul_inv_cancel₀ ht.ne', one_pow, one_smul,
    mul_comm (t^2) (-2:ℝ)] at bare
  have through (g : Chart d → ℝ) (v : Chart d → E) (a : ℝ) :
      (∫ z in ball (0 : Chart d) R, g z • (a • v z)) =
      a • ∫ z in ball (0 : Chart d) R, g z • v z := by
    rw [← integral_smul]
    exact integral_congr_ae (.of_forall fun z => smul_comm (g z) a (v z))
  rw [through, through]
  have normed := congrArg (fun v : E => c⁻¹ • v) bare
  simpa only [smul_smul, mul_comm c⁻¹ (-2*t^2), mul_assoc] using normed

/-- The two Coulomb poles in the exact product chart lose one power under
dilation, with reciprocal zero defined as zero. -/
theorem poles_positive_dilate {d : ℕ} (z : Chart d) {t : ℝ} (ht : 0 < t) :
    poles (t • z) = t⁻¹*poles z := by
  simp only [poles, pole, Prod.smul_fst, Prod.smul_snd, norm_smul,
    Real.norm_of_nonneg ht.le, mul_inv_rev, mul_add]
  ring

end ThermalCrystals.Ground.AxisBootstrap
