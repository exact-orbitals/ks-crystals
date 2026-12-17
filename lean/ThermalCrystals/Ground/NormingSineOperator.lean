import ThermalCrystals.Ground.NormingSineKernel
import ThermalCrystals.Ground.LaplaceSupport

/-! # Sine operators, the Laplace resolvent identity, and finite propagation of form pairings -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ComplexOrder InnerProductSpace CStarAlgebra
namespace ThermalCrystals.Ground

variable {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def normingSineOperator (ι : Q →L[ℂ] K) (a : ℝ) : K →L[ℂ] K :=
  cfc (normingSineKernel a) (formResolvent ι)

private theorem sine_spec_cont (a : ℝ) : Continuous (normingSineKernel a) := by
  have H : Continuous (Function.uncurry normingSineKernel ∘ fun x : ℝ => (a,x)) :=
    normingSineKernel_continuous.comp (continuous_const.prodMk continuous_id)
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using H

theorem norm_normingSineOperator (ι : Q →L[ℂ] K) (hc : ‖ι‖ ≤ 1) (a : ℝ) :
    ‖normingSineOperator ι a‖ ≤ 1 := by
  apply norm_cfc_le zero_le_one
  intro x hx
  have b := (spectrum_formResolvent_subset ι hc hx).2
  exact (normingSineKernel_bound a x).trans ((Real.sqrt_le_sqrt b).trans_eq Real.sqrt_one)

theorem normingSineOperator_time_bound (ι : Q →L[ℂ] K) (a b : ℝ) :
    ‖normingSineOperator ι a-normingSineOperator ι b‖ ≤ |a-b| := by
  unfold normingSineOperator
  rw [← cfc_sub (normingSineKernel a) (normingSineKernel b) (formResolvent ι)
    (sine_spec_cont a).continuousOn (sine_spec_cont b).continuousOn]
  exact norm_cfc_le (abs_nonneg _) (fun x _ => normingSineKernel_time_bound a b x)

theorem normingSineOperator_continuous (ι : Q →L[ℂ] K) : Continuous (normingSineOperator ι) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simpa only [NNReal.coe_one,one_mul,dist_eq_norm,Real.norm_eq_abs] using normingSineOperator_time_bound ι a b

/-- The physical shifted resolvent is the actual Bochner-Laplace transform of the bounded sine operators. -/
theorem normingSineOperator_laplace (ι : Q →L[ℂ] K) (hc : ‖ι‖ ≤ 1) {κ : ℝ} (hk : 0 < κ) :
    (∫ a in Ioi (0:ℝ), Real.exp (-(κ*a)) • normingSineOperator ι a) = normingShiftedResolvent ι κ := by
  let F := fun a x : ℝ => Real.exp (-(κ*a))*normingSineKernel a x
  let m := fun a : ℝ => Real.exp (-(κ*a))
  have fm : Continuous (Function.uncurry F) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst).neg).mul normingSineKernel_continuous
  have hcap : ∀ᵐ a ∂volume.restrict (Ioi (0:ℝ)), ∀ x ∈ spectrum ℝ (formResolvent ι), ‖F a x‖ ≤ m a := by
    apply ae_of_all
    intro a x hx
    have bd := (normingSineKernel_bound a x).trans
      ((Real.sqrt_le_sqrt (spectrum_formResolvent_subset ι hc hx).2).trans_eq Real.sqrt_one)
    simpa only [F,m,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),mul_one] using
      mul_le_mul_of_nonneg_left bd (Real.exp_pos (-(κ*a))).le
  have mi : IntegrableOn m (Ioi 0) := by simpa only [m,neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk) 0
  have key := cfc_setIntegral (μ := volume) measurableSet_Ioi F m (formResolvent ι)
    fm.continuousOn hcap mi.hasFiniteIntegral (isSelfAdjoint_formResolvent ι)
  calc _ = ∫ a in Ioi (0:ℝ), cfc (F a) (formResolvent ι) := by
            apply setIntegral_congr_fun measurableSet_Ioi
            intro a _
            exact (cfc_const_mul _ _ _ (sine_spec_cont a).continuousOn).symm
       _ = _ := key.symm.trans (cfc_congr (fun x hx =>
            normingSineKernel_laplace hk (spectrum_nonneg_of_nonneg (formResolvent_nonneg ι) hx)))

end ThermalCrystals.Ground
