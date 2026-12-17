import ThermalCrystals.Ground.NormingSineMoment
import ThermalCrystals.Ground.NormingSinePropagation
import ThermalCrystals.Ground.NormingWaveOperator

/-! # Finite propagation for both physical norming filters -/

noncomputable section
open MeasureTheory Set Polynomial
open scoped Topology ComplexOrder InnerProductSpace Polynomial
namespace ThermalCrystals.Ground

variable {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private theorem continuous_sine_row (a : ℝ) : Continuous (normingSineKernel a) := by
  have h : Continuous (Function.uncurry normingSineKernel ∘ fun r : ℝ => (a,r)) :=
    normingSineKernel_continuous.comp (continuous_const.prodMk continuous_id)
  exact h

private theorem sineMoment_joint (p : ℝ[X]) (τ : ℝ) :
    Continuous (fun z : ℝ × ℝ => p.eval z.1 * normingSineKernel (z.1*τ) z.2) := by
  have pair : Continuous (fun z : ℝ × ℝ => (z.1*τ,z.2)) :=
    (continuous_fst.mul continuous_const).prodMk continuous_snd
  have sine : Continuous (Function.uncurry normingSineKernel ∘ (fun z : ℝ × ℝ => (z.1*τ,z.2))) :=
    normingSineKernel_continuous.comp pair
  have pol : Continuous (fun z : ℝ × ℝ => p.eval z.1) := p.continuous.comp continuous_fst
  exact pol.mul sine

/-- Polynomial averaging in compact time commutes with the actual form resolvent calculus. -/
theorem normingSineMoment_cfc (ι : Q →L[ℂ] K) (hc : ‖ι‖ ≤ 1) (p : ℝ[X]) (τ : ℝ) :
    cfc (normingSineMoment p τ) (formResolvent ι) =
      ∫ a in (-1:ℝ)..1, p.eval a • normingSineOperator ι (a*τ) := by
  let F := fun a r : ℝ => p.eval a * normingSineKernel (a*τ) r
  have hj : Continuous (Function.uncurry F) := sineMoment_joint p τ
  have hle : (-1:ℝ) ≤ 1 := by norm_num
  have major : ∀ᵐ a ∂volume.restrict (Ioc (-1:ℝ) 1), ∀ r ∈ spectrum ℝ (formResolvent ι),
      ‖F a r‖ ≤ |p.eval a| := by
    apply ae_of_all
    intro a r hr
    have bd := (normingSineKernel_bound (a*τ) r).trans
      ((Real.sqrt_le_sqrt (spectrum_formResolvent_subset ι hc hr).2).trans_eq Real.sqrt_one)
    exact (abs_mul _ _).le.trans (mul_le_of_le_one_right (abs_nonneg _) bd)
  have mi := (p.continuous.abs.intervalIntegrable (-1) 1 (μ := volume)).1
  rw [show normingSineMoment p τ = (fun r => ∫ a in Ioc (-1:ℝ) 1, F a r) by
    funext r; exact intervalIntegral.integral_of_le hle]
  rw [cfc_setIntegral (μ := volume) measurableSet_Ioc F (fun a => |p.eval a|) (formResolvent ι)
    hj.continuousOn major (by simpa [uIoc_of_le hle] using mi.hasFiniteIntegral)
    (isSelfAdjoint_formResolvent ι),intervalIntegral.integral_of_le hle]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro a _
  exact cfc_const_mul _ _ _ (continuous_sine_row (a*τ)).continuousOn

private theorem sineOperator_neg (ι : Q →L[ℂ] K) (t : ℝ) :
    normingSineOperator ι (-t) = -normingSineOperator ι t := by
  unfold normingSineOperator
  rw [← cfc_neg (normingSineKernel t) (formResolvent ι)]
  apply cfc_congr
  intro r _
  simp [normingSineKernel, neg_div]

private theorem moment_continuous {p : ℝ[X]} {τ : ℝ} : Continuous (normingSineMoment p τ) := by
  have hj : Continuous ((fun z : ℝ × ℝ => p.eval z.1 * normingSineKernel (z.1*τ) z.2) ∘ Prod.swap) :=
    (sineMoment_joint p τ).comp continuous_swap
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun r a : ℝ => p.eval a * normingSineKernel (a*τ) r) hj (-1) 1

/-- Off-diagonal decay of the actual shifted resolvent through distance D implies that both
T and AT vanish on the same pair, including the endpoint τ = D. -/
theorem normingWavePower_pair_vanish {ι : Q →L[ℂ] K} (hc : ‖ι‖ ≤ 1) (u v : K)
    {τ D C : ℝ} (hτ : 0 < τ) (reach : τ ≤ D)
    (decay : ∀ κ : ℝ, 0 < κ → ‖inner ℂ u (normingShiftedResolvent ι κ v)‖ ≤ C*Real.exp (-(D*κ))) :
    inner ℂ u (normingWavePower ι τ 0 v) = 0 ∧ inner ℂ u (normingWavePower ι τ 1 v) = 0 := by
  let P : (K →L[ℂ] K) →L[ℝ] ℂ :=
    ((innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ K v)).restrictScalars ℝ
  have pos := normingSine_pair_vanish hc u v (hτ.trans_le reach) decay
  have onTime (a : ℝ) (ha : a ∈ Icc (-1:ℝ) 1) : P (normingSineOperator ι (a*τ)) = 0 := by
    have hab := mul_le_mul_of_nonneg_right (abs_le.mpr ha) hτ.le
    rw [one_mul] at hab
    have bound : |a*τ| ≤ D := by rw [abs_mul,abs_of_pos hτ]; exact hab.trans reach
    by_cases ht : 0 ≤ a*τ
    · exact pos _ ⟨ht,(le_abs_self _).trans bound⟩
    · have hn : -a*τ ≤ D := by rw [neg_mul,← abs_of_neg (lt_of_not_ge ht),abs_mul,abs_of_pos hτ]; exact hab.trans reach
      have q : P (normingSineOperator ι (-(a*τ))) = 0 := pos _ ⟨by linarith,by linarith⟩
      simpa [sineOperator_neg] using q
  have van (p : ℝ[X]) : P (cfc (normingSineMoment p τ) (formResolvent ι)) = 0 := by
    rw [normingSineMoment_cfc ι hc]
    have ci : Continuous (fun a : ℝ => p.eval a • normingSineOperator ι (a*τ)) :=
      p.continuous.smul ((normingSineOperator_continuous ι).comp (continuous_id.mul continuous_const))
    rw [← P.intervalIntegral_comp_comm (ci.intervalIntegrable _ _)]
    calc _ = ∫ _ in (-1:ℝ)..1, (0:ℂ) := by
              apply intervalIntegral.integral_congr
              intro a ha
              rw [uIcc_of_le (by norm_num)] at ha
              simp [onTime a ha]
         _ = 0 := by simp
  have scaled (p : ℝ[X]) (c : ℝ) :
      P (cfc (fun r => c*normingSineMoment p τ r) (formResolvent ι)) = 0 := by
    rw [cfc_const_mul _ _ _ moment_continuous.continuousOn,P.map_smul,van,smul_zero]
  change P (normingWavePower ι τ 0) = 0 ∧ P (normingWavePower ι τ 1) = 0
  constructor
  · have e : normingWavePower ι τ 0 = cfc (fun r => -τ⁻¹ *
        normingSineMoment normingTimePolynomial.derivative τ r) (formResolvent ι) :=
      cfc_congr (fun r _ => by simpa using (normingSineMoment_filters hτ r).1)
    rw [e]; apply scaled
  · have e : normingWavePower ι τ 1 = cfc (fun r => (τ^3)⁻¹ *
        normingSineMoment normingTimePolynomial.derivative.derivative.derivative τ r) (formResolvent ι) :=
      cfc_congr (fun r _ => by simpa using (normingSineMoment_filters hτ r).2)
    rw [e]; apply scaled

end ThermalCrystals.Ground
