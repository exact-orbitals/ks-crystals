module

public import ThermalCrystals.Ground.AxisBootstrapHarmonicTest
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Classical joint harmonicity of the expansion coefficients -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff Asymptotics
namespace ThermalCrystals.Ground.AxisBootstrap

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The vector-valued Laplacian in the orthonormal joint coordinates. -/
def cartesianLaplacian (F : Chart d → E) (z : Chart d) : E :=
  ∑ i : Coord d, fderiv ℝ (fun w => fderiv ℝ F w (axis i)) z (axis i)

theorem smooth_direction {F : Chart d → E} (h : ContDiff ℝ ∞ F) (v : Chart d) :
    ContDiff ℝ ∞ (fun w => fderiv ℝ F w v) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem cartesianLaplacian_smooth {F : Chart d → E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (cartesianLaplacian F) :=
  ContDiff.sum fun i _ => smooth_direction (smooth_direction hF (axis i)) (axis i)

private theorem integral_derivative {φ : Chart d → ℝ} {F : Chart d → E}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hF : ContDiff ℝ ∞ F) (v : Chart d) :
    (∫ z, φ z • fderiv ℝ F z v) = - ∫ z, fderiv ℝ φ z v • F z := by
  let : (volume : Measure (Chart d)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  apply integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
  · exact ((smooth_direction hφ v).continuous.smul hF.continuous).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v).smul_right
  · exact (hφ.continuous.smul (smooth_direction hF v).continuous).integrable_of_hasCompactSupport hc.smul_right
  · exact (hφ.continuous.smul hF.continuous).integrable_of_hasCompactSupport hc.smul_right
  · exact fun _ _ => (hφ.differentiable (by simp)).differentiableAt
  · exact fun _ _ => (hF.differentiable (by simp)).differentiableAt

theorem integral_laplacian_test {φ : Chart d → ℝ} {F : Chart d → E}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hF : ContDiff ℝ ∞ F) :
    (∫ z, laplacian φ z • F z) = ∫ z, φ z • cartesianLaplacian F z := by
  have hφ₂ (i : Coord d) := smooth_direction (smooth_direction hφ (axis i)) (axis i)
  have hF₂ (i : Coord d) := smooth_direction (smooth_direction hF (axis i)) (axis i)
  have hL (i : Coord d) : Integrable (fun z => fderiv ℝ (fun w => fderiv ℝ φ w (axis i)) z (axis i) • F z) :=
    ((hφ₂ i).continuous.smul hF.continuous).integrable_of_hasCompactSupport
      ((hc.fderiv_apply ℝ (axis i)).fderiv_apply ℝ (axis i)).smul_right
  have hR (i : Coord d) : Integrable (fun z => φ z • fderiv ℝ (fun w => fderiv ℝ F w (axis i)) z (axis i)) :=
    (hφ.continuous.smul (hF₂ i).continuous).integrable_of_hasCompactSupport hc.smul_right
  simp only [laplacian,cartesianLaplacian,Finset.sum_smul,Finset.smul_sum,
    integral_finsetSum _ (fun i _ => hL i),integral_finsetSum _ (fun i _ => hR i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_derivative hφ hc (smooth_direction hF (axis i)),
    integral_derivative (smooth_direction hφ (axis i)) (hc.fderiv_apply ℝ (axis i)) hF,neg_neg]

theorem cartesianLaplacian_const_smul {F : Chart d → E} (hF : ContDiff ℝ ∞ F) (b : ℝ) (z : Chart d) :
    cartesianLaplacian (fun w => b • F w) z = b • cartesianLaplacian F z := by
  simp only [cartesianLaplacian,fderiv_fun_const_smul (hF.differentiable (by simp) _),
    smul_apply,fderiv_fun_const_smul ((smooth_direction hF _).differentiable (by simp) _),Finset.smul_sum]

theorem cartesianLaplacian_dilate {F : Chart d → E} (hF : ContDiff ℝ ∞ F) (a : ℝ) (z : Chart d) :
    cartesianLaplacian (fun w => F (a • w)) z = a^2 • cartesianLaplacian F (a•z) := by
  have hD (i : Coord d) : Differentiable ℝ (fun w => fderiv ℝ F (a•w) (axis i)) :=
    ((smooth_direction hF (axis i)).comp (contDiff_id.const_smul a)).differentiable (by simp)
  simp only [cartesianLaplacian,fderiv_comp_smul,smul_apply,
    fderiv_fun_const_smul (hD _ _),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change a • fderiv ℝ (fun w => (fun p : Chart d => fderiv ℝ F p (axis i)) (a•w)) z (axis i) = _
  rw [fderiv_comp_smul (f := fun p : Chart d => fderiv ℝ F p (axis i)) a,smul_apply,smul_smul,sq]

/-- Each fixed homogeneous term is a harmonic polynomial throughout the joint
Euclidean space. The harmonic equation follows from the PDE on a single neighbourhood. -/
theorem WeakPoissonOn.harmonic_coefficient [CompleteSpace E] {u f : Chart d → E} {L β : ℝ} {m : ℕ}
    (hL : 0<L) (hmβ : (m:ℝ)≤β) (hpde : WeakPoissonOn (ball 0 L) u f) (hf : IntegrableOn f (ball 0 L))
    (hcont : ContinuousOn u (ball 0 L)) (hsource : VanishingSource f β)
    {P : FormalMultilinearSeries ℝ (Chart d) E}
    (expansion : (fun z => u z-polynomial P m z) =o[𝓝 0] fun z => radius z^β)
    {k : ℕ} (hk : k≤m) (z : Chart d) : cartesianLaplacian (homogeneousTerm P k) z=0 := by
  let H := homogeneousTerm P k
  have hH : ContDiff ℝ ∞ H := homogeneousTerm_smooth P k
  have smooth := (cartesianLaplacian_smooth hH).continuous
  have htest {φ : Chart d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ⊆ball 0 1) :
      (∫ w, φ w • cartesianLaplacian H w)=0 := by
    rw [← integral_laplacian_test hφ hc hH,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball 0 2) (fun w hw => ?_)]
    · exact hpde.harmonic_coefficient_test hL hmβ hf hcont hsource expansion hφ (hs.trans ball_subset_closedBall) k hk
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hw ((ball_subset_ball (by norm_num : (1:ℝ)≤2)) (hs (laplacian_tsupport φ h)))),zero_smul]
  have hae := isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (smooth.locallyIntegrable.locallyIntegrableOn (s := ball (0:Chart d) 1)) (fun φ hφ hc hs => htest hφ hc hs)
  have localZero := Measure.eqOn_open_of_ae_eq (f := cartesianLaplacian H) (g := fun _ => 0)
    ((ae_restrict_iff' measurableSet_ball).mpr hae) isOpen_ball smooth.continuousOn continuousOn_const
  let a := (1+‖z‖)⁻¹
  have ha : 0<a := inv_pos.mpr (by positivity)
  have haz : a•z∈ball (0:Chart d) 1 := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg ha.le,show a=(1+‖z‖)⁻¹ by rfl,inv_mul_eq_div,div_lt_one (by positivity)]
    linarith
  have hz := localZero haz
  have identity : (fun w => H (a•w)) = fun w => a^k • H w := funext fun w => homogeneousTerm_smul P k w a
  have scaled := congrArg (fun F => cartesianLaplacian F z) identity
  change cartesianLaplacian (fun w => H (a•w)) z=cartesianLaplacian (fun w => a^k • H w) z at scaled
  rw [cartesianLaplacian_dilate hH,cartesianLaplacian_const_smul hH,hz,smul_zero] at scaled
  exact (smul_eq_zero.mp scaled.symm).resolve_left (pow_ne_zero _ ha.ne')

end ThermalCrystals.Ground.AxisBootstrap
