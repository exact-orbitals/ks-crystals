import ThermalCrystals.Ground.NormingSineOperator

/-! # Finite propagation for the physical sine pairing from the shifted-resolvent estimate -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ComplexOrder
namespace ThermalCrystals.Ground

variable {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Scalarization can be any continuous real-linear reading of the operator; this includes
the real and imaginary parts of each off-diagonal physical pairing. -/
theorem normingSineOperator_vanish {ι : Q →L[ℂ] K} (hc : ‖ι‖ ≤ 1)
    (P : (K →L[ℂ] K) →L[ℝ] ℝ) {D C : ℝ} (hD : 0 < D)
    (decay : ∀ κ : ℝ, 0 < κ → |P (normingShiftedResolvent ι κ)| ≤ C*Real.exp (-(D*κ))) :
    ∀ t ∈ Icc (0:ℝ) D, P (normingSineOperator ι t) = 0 := by
  let f (t : ℝ) := P (normingSineOperator ι t)
  have fc : Continuous f := P.continuous.comp (normingSineOperator_continuous ι)
  have bound (s : ℝ) : |f s| ≤ ‖P‖ := (P.le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left (norm_normingSineOperator ι hc s) (norm_nonneg _)).trans_eq (mul_one _))
  apply laplace_support_eq_zero (D := D) (C := C) (K₀ := 1) (B := ‖P‖) hD fc.continuousOn
    (fun s _ => bound s)
  intro κ hκ
  have hk : 0 < κ := zero_lt_one.trans_le hκ
  let m := fun a : ℝ => Real.exp (-(κ*a))
  have mi : IntegrableOn m (Ioi 0) := by simpa only [m,neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk) 0
  have hi : IntegrableOn (fun a => m a • normingSineOperator ι a) (Ioi 0) := by
    apply mi.mono' (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).smul
      (normingSineOperator_continuous ι)).aestronglyMeasurable)
    refine ae_of_all _ (fun a => ?_)
    change ‖Real.exp (-(κ*a)) • normingSineOperator ι a‖ ≤ Real.exp (-(κ*a))
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (norm_normingSineOperator ι hc a) (Real.exp_pos _).le
  have id : (∫ a in Ioi (0:ℝ), m a*f a) = P (normingShiftedResolvent ι κ) := by
    rw [← normingSineOperator_laplace ι hc hk,← P.integral_comp_comm hi]
    exact setIntegral_congr_fun measurableSet_Ioi (fun a _ => by simp [f,m,smul_eq_mul])
  exact (congrArg abs id).le.trans (decay κ hk)

/-- Both real and imaginary parts vanish through the first arrival time. -/
theorem normingSine_pair_vanish {ι : Q →L[ℂ] K} (hc : ‖ι‖ ≤ 1) (u v : K)
    {D C : ℝ} (hD : 0 < D)
    (decay : ∀ κ : ℝ, 0 < κ → ‖inner ℂ u (normingShiftedResolvent ι κ v)‖ ≤ C*Real.exp (-(D*κ))) :
    ∀ t ∈ Icc (0:ℝ) D, inner ℂ u (normingSineOperator ι t v) = 0 := by
  let p : (K →L[ℂ] K) →L[ℝ] ℂ :=
    ((innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ K v)).restrictScalars ℝ
  intro t ht
  apply Complex.ext
  · exact normingSineOperator_vanish hc (Complex.reCLM.comp p) hD
      (fun κ hk => (Complex.abs_re_le_norm _).trans (decay κ hk)) t ht
  · exact normingSineOperator_vanish hc (Complex.imCLM.comp p) hD
      (fun κ hk => (Complex.abs_im_le_norm _).trans (decay κ hk)) t ht

end ThermalCrystals.Ground
