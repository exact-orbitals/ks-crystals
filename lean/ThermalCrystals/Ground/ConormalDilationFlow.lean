module

public import ThermalCrystals.Ground.ConormalTestFlow

/-! # Weak difference quotients along the physical dilation flow -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology
namespace ThermalCrystals.Ground.ColumnRegularity

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- The negative formal adjoint of dilation acting on a scalar test. -/
private def dilationAdjoint (φ : Phys → ℝ) (x : Phys) := 3*φ x + fderiv ℝ φ x x

private theorem dilationAdjoint_continuous {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (dilationAdjoint φ) :=
  (continuous_const.mul hφ.continuous).add ((hφ.continuous_fderiv (by simp)).clm_apply continuous_id)

private theorem dilationAdjoint_support (φ : Phys → ℝ) : tsupport (dilationAdjoint φ) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra h
  have hφ := image_eq_zero_of_notMem_tsupport h
  have hd := image_eq_zero_of_notMem_tsupport (fun hw => h (tsupport_fderiv_subset ℝ hw))
  exact hx (by simp [dilationAdjoint,hφ,hd])

private theorem pullTest_deriv {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : Phys) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-3*s)*φ (Real.exp (-s) • x))
      (-Real.exp (-3*t)*dilationAdjoint φ (Real.exp (-t) • x)) t := by
  have h₁ : HasDerivAt (fun s : ℝ => Real.exp (-3*s)) (-3*Real.exp (-3*t)) t := by
    convert ((hasDerivAt_id t).const_mul (-3:ℝ)).exp using 1 <;> simp [mul_comm]
  have h₂ : HasDerivAt (fun s : ℝ => Real.exp (-s) • x) (-(Real.exp (-t) • x)) t := by
    convert ((hasDerivAt_id t).neg.exp.smul_const x) using 1 <;> simp
  have h := h₁.mul (((hφ.differentiable (by simp) (Real.exp (-t) • x)).hasFDerivAt).comp_hasDerivAt t h₂)
  apply h.congr_deriv
  simp only [dilationAdjoint,map_neg,Function.comp_apply]
  ring

/-- Differentiating the transported scalar test against the local L² column
gives the adjoint −(Λ+3) at zero. Compact support provides one integrable majorant
for all small positive and negative increments. -/
theorem adjoint_dilation_deriv {u : Phys → H} (hu : MemLp u 2 (volume : Measure Phys))
    (φ : Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    HasDerivAt (fun t : ℝ => ∫ x : Phys, (Real.exp (-3*t)*φ (Real.exp (-t) • x)) • u x)
      (-∫ x, (ConormalGenerator.dilation.testDerivative φ x+3*φ x) • u x) 0 := by
  let p := dilationAdjoint φ
  have hp : Continuous p := dilationAdjoint_continuous hφ
  have hpc : HasCompactSupport p := hc.of_isClosed_subset (isClosed_tsupport _) (dilationAdjoint_support φ)
  obtain ⟨D,hD⟩ := hpc.exists_bound_of_continuous hp
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall 0
  let f := fun t (x : Phys) => Real.exp (-3*t)*φ (Real.exp (-t) • x)
  let df := fun t (x : Phys) => -Real.exp (-3*t)*p (Real.exp (-t) • x)
  have hF (t : ℝ) : Continuous (f t) :=
    continuous_const.mul (hφ.continuous.comp (continuous_const_smul _))
  have hf₀ : f 0 = φ := by funext x; simp [f]
  have hd₀ : df 0 = -p := by funext x; simp [df]
  have hb (x : Phys) (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) :
      |df t x| ≤ (closedBall (0:Phys) (Real.exp 1*max R 1)).indicator (fun _ => Real.exp 3*D) x := by
    by_cases hx : x ∈ closedBall (0:Phys) (Real.exp 1*max R 1)
    · rw [indicator_of_mem hx]
      simp only [df,abs_mul,abs_neg,abs_of_pos (Real.exp_pos _)]
      have he : Real.exp (-3*t) ≤ Real.exp 3 := Real.exp_le_exp.mpr (by linarith [ht.1])
      exact mul_le_mul he (hD _) (abs_nonneg _) (Real.exp_pos _).le
    · have hn : Real.exp (-t) • x ∉ tsupport p := by
        intro h
        have hs := hR (dilationAdjoint_support φ h)
        rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at hs
        apply hx
        apply mem_closedBall_zero_iff.mpr
        have hr : Real.exp t*(Real.exp (-t)*‖x‖) = ‖x‖ := by rw [←mul_assoc,←Real.exp_add]; simp
        rw [←hr]
        exact mul_le_mul (Real.exp_le_exp.mpr ht.2.le) (hs.trans (le_max_left _ _)) (by positivity) (Real.exp_pos _).le
      simp [df,hx,image_eq_zero_of_notMem_tsupport hn]
  have h := local_testFlow_deriv (hu.locallyIntegrable (by norm_num)) f df hF
    (hf₀ ▸ hc) (hd₀ ▸ hp.neg) (pullTest_deriv hφ) _ _ hb
  apply h.congr_deriv
  simp only [hd₀,Pi.neg_apply,p,dilationAdjoint,neg_smul,integral_neg,ConormalGenerator.testDerivative_dilation,add_comm]

omit [CompleteSpace H] in
/-- Exact change of variables for the transported column, before taking a
derivative. The Jacobian has exponent three in this tag. -/
theorem dilation_test_change (u : Phys → H) (φ : Phys → ℝ) (t : ℝ) :
    (∫ x : Phys, φ x • u (Real.exp t • x)) =
      ∫ x : Phys, (Real.exp (-3*t)*φ (Real.exp (-t) • x)) • u x := by
  let f := fun y : Phys => φ (Real.exp (-t) • y) • u y
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure Phys) f (Real.exp t) (hR := (Real.exp_pos _).le)
  have hl (x : Phys) : f (Real.exp t • x) = φ x • u (Real.exp t • x) := by
    simp [f,Real.exp_neg,smul_smul]
  have hn : Module.finrank ℝ Phys = 3 := finrank_euclideanSpace_fin
  simp only [hl,hn] at h
  rw [h]
  have he : (Real.exp t^3)⁻¹ = Real.exp (-3*t) := by
    rw [show -3*t= -(3*t) by ring,Real.exp_neg,show 3*t=(3:ℕ)*t by norm_num,Real.exp_nat_mul]
  simp only [he,←integral_smul,smul_smul,f]

/-- The weak derivative of the physical dilation difference quotient uses the transported column. -/
theorem dilation_weak_deriv_transport {u : Phys → H} (hu : MemLp u 2 (volume : Measure Phys))
    (φ : Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    HasDerivAt (fun t : ℝ => ∫ x : Phys, φ x • u (Real.exp t • x))
      (-∫ x, (ConormalGenerator.dilation.testDerivative φ x+3*φ x) • u x) 0 := by
  simp_rw [dilation_test_change u φ]
  exact adjoint_dilation_deriv hu φ hφ hc

end ThermalCrystals.Ground.ColumnRegularity
