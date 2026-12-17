import ThermalCrystals.Ground.NormingWaveOperator

/-! # Form energies and approximation for the bounded wave filter -/

noncomputable section
open scoped ComplexOrder InnerProductSpace CStarAlgebra
namespace ThermalCrystals.Ground
variable {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private theorem normingWave_factor_apply (ι : Q →L[ℂ] K) {τ : ℝ} (hτ : 0 < τ)
    {k : ℕ} (hk : k+1 ≤ 2) (v : K) :
    ι (ContinuousLinearMap.adjoint ι (normingWavePower ι τ (k+1) v)) = normingWavePower ι τ k v :=
  DFunLike.congr_fun (normingWavePower_factor ι hτ hk) v

/-- The error bound holds directly on every form vector, including outside the
operator domain. The squared operator norm is estimated at the same bounded resolvent. -/
theorem normingWave_approx (ι : Q →L[ℂ] K) {τ : ℝ} (hτ : 0 < τ) (u : Q) :
    ‖ι u - normingWavePower ι τ 0 (ι u)‖ ≤ τ*‖u‖ := by
  let G := formResolvent ι
  let b : ℝ → ℝ := fun x => 1-waveFilter τ x
  have bc : Continuous b := continuous_const.sub (continuous_waveFilter hτ)
  let B := cfc b G
  have sa : IsSelfAdjoint G := isSelfAdjoint_formResolvent ι
  have bs : IsSelfAdjoint B := cfc_predicate b G
  have BB : B = 1 - normingWavePower ι τ 0 := by
    unfold B b normingWavePower
    simp only [pow_zero,div_one]
    rw [cfc_sub (fun _ : ℝ => 1) (waveFilter τ) G continuous_const.continuousOn
      (continuous_waveFilter hτ).continuousOn,cfc_const_one ℝ G sa]
  let T := B.comp ι
  have norm_sq : ‖T‖*‖T‖ = ‖T.comp (ContinuousLinearMap.adjoint T)‖ := by
    simpa only [ContinuousLinearMap.adjoint_adjoint,LinearIsometryEquiv.norm_map] using
      (ContinuousLinearMap.norm_adjoint_comp_self (ContinuousLinearMap.adjoint T)).symm
  have op : T.comp (ContinuousLinearMap.adjoint T) = B * G * B := by
    have bad : ContinuousLinearMap.adjoint B = B := bs.star_eq
    unfold T G formResolvent
    rw [ContinuousLinearMap.adjoint_comp,bad]
    rfl
  have cfcE : B*G*B = cfc (fun x => b x*x*b x) G := by
    conv_lhs => lhs; rhs; rw [← cfc_id ℝ G sa]
    unfold B
    rw [← cfc_mul b (id : ℝ → ℝ) G bc.continuousOn continuous_id.continuousOn,
        ← cfc_mul (fun x => b x * id x) b G (bc.mul continuous_id).continuousOn bc.continuousOn]
    rfl
  have bound : ‖cfc (fun x => b x*x*b x) G‖ ≤ τ^2 := by
    apply norm_cfc_le (sq_nonneg _)
    intro x hx
    have hx0 := spectrum_nonneg_of_nonneg (formResolvent_nonneg ι) hx
    have h := one_sub_waveFilter_mul_sqrt_le hτ hx0
    have sq := mul_self_le_mul_self (by positivity : 0 ≤ |1-waveFilter τ x| * Real.sqrt x) h
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hx0]
    calc _ = (|1-waveFilter τ x| * Real.sqrt x)*(|1-waveFilter τ x| * Real.sqrt x) := by
                dsimp only [b]
                calc _ = |1-waveFilter τ x|^2*x := by ring
                     _ = |1-waveFilter τ x|^2*(Real.sqrt x)^2 := by rw [Real.sq_sqrt hx0]
                     _ = _ := by ring
         _ ≤ _ := by simpa [pow_two] using sq
  rw [← cfcE,← op,← norm_sq] at bound
  have hn : ‖T‖ ≤ τ := by nlinarith [norm_nonneg T]
  have h := (T.le_opNorm u).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  simpa only [T,BB,ContinuousLinearMap.comp_apply,sub_apply,one_apply_eq_self] using h

end ThermalCrystals.Ground
