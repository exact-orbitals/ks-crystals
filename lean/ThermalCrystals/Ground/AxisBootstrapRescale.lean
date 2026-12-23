module

public import ThermalCrystals.Ground.AxisBootstrapNeighborhood

/-! # The distributional equation in a fixed blow-up chart -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.AxisBootstrap

theorem laplacian_tsupport {d : ℕ} (φ : Chart d → ℝ) : tsupport (laplacian φ) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra hn
  apply hz
  apply Finset.sum_eq_zero
  intro i _
  have hn1 : z ∉ tsupport (fun x => fderiv ℝ φ x (axis i)) :=
    fun h => hn ((tsupport_fderiv_apply_subset (f := φ) ℝ (axis i)) h)
  rw [fderiv_of_notMem_tsupport ℝ hn1]
  rfl

theorem laplacian_smooth {d : ℕ} {φ : Chart d → ℝ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (laplacian φ) := by
  have D {F : Chart d → ℝ} (h : ContDiff ℝ ∞ F) (v : Chart d) :
      ContDiff ℝ ∞ (fun w => fderiv ℝ F w v) := (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact ContDiff.sum (fun i _ => D (D hφ (axis i)) (axis i))

private theorem support_rescale {d : ℕ} {φ : Chart d → ℝ} (hφ : tsupport φ ⊆ closedBall 0 1)
    {t : ℝ} (ht : 0<t) : tsupport (fun x : Chart d => φ (t⁻¹•x)) ⊆ closedBall 0 t := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hn
  have H := hφ (subset_tsupport φ hx)
  rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),inv_mul_eq_div,
    div_le_one ht] at H
  exact hn (mem_closedBall_zero_iff.mpr H)

theorem setIntegral_replace {X E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s T : Set X} (hsub : s⊆T) {g : X→E} (hg : ∀ x∉s, g x=0) :
    (∫ x in T, g x ∂μ) = ∫ x in s, g x ∂μ := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg (μ := μ.restrict T),Measure.restrict_restrict_of_subset hsub]

/-- Positive dilation of Bochner integrals, with the joint volume exponent. -/
theorem setIntegral_unit_dilate {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Chart d → E) {t : ℝ} (ht : 0<t) :
    (∫ z in ball (0 : Chart d) 2, F (t•z)) = (t^(dimension d))⁻¹ • ∫ z in ball (0:Chart d) (2*t), F z := by
  let : (volume : Measure (Chart d)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  have h := Measure.setIntegral_comp_smul_of_pos volume F (ball (0:Chart d) 2) ht
  rw [_root_.smul_ball ht.ne',Real.norm_of_nonneg ht.le,smul_zero,mul_comm t (2:ℝ)] at h
  simpa only [show Module.finrank ℝ (Chart d)=dimension d by simp [Chart,Dim,dimension]] using h

/-- Every compactly supported unit-chart test obeys the signed rescaled equation.
There are two powers of length and no residual dimension factor. -/
theorem WeakPoissonOn.rescale {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u f : Chart d → E} {L t : ℝ} (hpde : WeakPoissonOn (ball 0 L) u f) (ht : 0<t) (hL : 2*t≤L)
    {φ : Chart d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ⊆closedBall 0 1) :
    (∫ z in ball 0 2, laplacian φ z • u (t•z)) = (-2*t^2:ℝ) • ∫ z in ball 0 2, φ z • f (t•z) := by
  let ψ (x : Chart d) := φ (t⁻¹•x)
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_id.const_smul t⁻¹)
  have hψs := support_rescale hs ht
  have hψc : HasCompactSupport ψ := (isCompact_closedBall 0 t).of_isClosed_subset (isClosed_tsupport _) hψs
  have hball : closedBall (0:Chart d) t⊆ball 0 (2*t) := closedBall_subset_ball (by linarith)
  have hΩ := ball_subset_ball (x := (0:Chart d)) hL
  have H := hpde ψ hψ hψc (hψs.trans (hball.trans hΩ))
  have h0 {g : Chart d → ℝ} (hg : tsupport g⊆closedBall 0 t) (v : Chart d → E) (x : Chart d)
      (hx : x∉ball 0 (2*t)) : g x • v x=0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun he => hx (hball (hg he))),zero_smul]
  rw [setIntegral_replace hΩ (h0 ((laplacian_tsupport ψ).trans hψs) u),setIntegral_replace hΩ (h0 hψs f)] at H
  have lap (z : Chart d) : laplacian ψ z=(t⁻¹)^2*laplacian φ (t⁻¹•z) := by
    simpa only [zero_add,one_mul] using affine_laplacian hφ 1 t⁻¹ 0 z
  simp only [lap,mul_smul,integral_smul] at H
  have ht' : t⁻¹*t=1 := inv_mul_cancel₀ ht.ne'
  have pull (g : Chart d → ℝ) (v : Chart d → E) := setIntegral_unit_dilate (fun z => g (t⁻¹•z) • v z) ht
  simp only [smul_smul,ht',one_smul] at pull
  have hscaled := congrArg (fun e : E => (t^(dimension d))⁻¹ • e) H
  change (t^(dimension d))⁻¹ • ((t⁻¹)^2 • _) = (t^(dimension d))⁻¹ • ((-2:ℝ) • _) at hscaled
  rw [smul_comm (t^(dimension d))⁻¹ ((t⁻¹)^2),smul_comm (t^(dimension d))⁻¹ (-2:ℝ),
    ← pull (laplacian φ) u] at hscaled
  change (t⁻¹)^2 • _ = (-2:ℝ) • ((t^(dimension d))⁻¹ • ∫ z in ball 0 (2*t), φ (t⁻¹•z) • f z) at hscaled
  rw [← pull φ f] at hscaled
  have hc := congrArg (fun e : E => t^2 • e) hscaled
  simpa only [smul_smul,← mul_pow,mul_inv_cancel₀ ht.ne',one_pow,one_smul,mul_comm (t^2) (-2:ℝ)] using hc

end ThermalCrystals.Ground.AxisBootstrap
