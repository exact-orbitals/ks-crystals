import ThermalCrystals.Ground.NormingWaveOperator

/-! # The shifted form resolvent and its variational equation -/

noncomputable section
open scoped ComplexOrder InnerProductSpace CStarAlgebra
namespace ThermalCrystals.Ground

variable {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Bounded functional calculus of the same unshifted frozen form resolvent. -/
def normingShiftedResolvent (ι : Q →L[ℂ] K) (κ : ℝ) : K →L[ℂ] K :=
  cfc (fun x : ℝ => x/(1+κ^2*x)) (formResolvent ι)

private def normingShiftFactor (ι : Q →L[ℂ] K) (κ : ℝ) : K →L[ℂ] K :=
  cfc (fun x : ℝ => (1+κ^2*x)⁻¹) (formResolvent ι)

private theorem shift_cont (ι : Q →L[ℂ] K) (κ : ℝ) :
    ContinuousOn (fun x : ℝ => (1+κ^2*x)⁻¹) (spectrum ℝ (formResolvent ι)) := by
  apply (continuous_const.add (continuous_const.mul continuous_id)).continuousOn.inv₀
  intro x hx
  change 1+κ^2*x ≠ 0
  have hx0 := spectrum_nonneg_of_nonneg (formResolvent_nonneg ι) hx
  positivity

theorem normingShiftedResolvent_factor (ι : Q →L[ℂ] K) (κ : ℝ) :
    formResolvent ι * cfc (fun x : ℝ => (1+κ^2*x)⁻¹) (formResolvent ι) =
      normingShiftedResolvent ι κ := by
  let G := formResolvent ι
  have sa : IsSelfAdjoint G := isSelfAdjoint_formResolvent ι
  change G * _ = _
  conv_lhs => lhs; rw [← cfc_id ℝ G sa]
  rw [← cfc_mul (id : ℝ → ℝ) _ G continuous_id.continuousOn (shift_cont ι κ)]
  unfold normingShiftedResolvent
  exact cfc_congr (fun _ _ => (div_eq_mul_inv ..).symm)

private theorem shift_add_resolvent (ι : Q →L[ℂ] K) (κ : ℝ) :
    normingShiftFactor ι κ + κ^2 • normingShiftedResolvent ι κ = 1 := by
  let G := formResolvent ι
  let f := fun x : ℝ => (1+κ^2*x)⁻¹
  let g := fun x : ℝ => x/(1+κ^2*x)
  have cf : ContinuousOn f (spectrum ℝ G) := shift_cont ι κ
  have cg : ContinuousOn g (spectrum ℝ G) := by simpa only [g,f,div_eq_mul_inv,Pi.mul_apply,Pi.mul_def,id_eq] using continuous_id.continuousOn.mul cf
  change cfc f G + κ^2 • cfc g G = 1
  rw [← cfc_const_mul (κ^2) g G cg,← cfc_add G f (fun x => κ^2*g x) cf (continuousOn_const.mul cg)]
  calc _ = cfc (fun _ : ℝ => 1) G := by
              apply cfc_congr
              intro x hx
              have hx0 := spectrum_nonneg_of_nonneg (formResolvent_nonneg ι) hx
              have hp : 0 < 1+κ^2*x := by positivity
              dsimp only [f,g]
              field_simp [hp.ne']
       _ = 1 := cfc_const_one ℝ G (isSelfAdjoint_formResolvent ι)

/-- Solving in the form domain produces a vector with exactly the functional-calculus
image and the shifted weak equation on every test in Q. -/
theorem normingShiftedResolvent_weak (ι : Q →L[ℂ] K) (κ : ℝ) (v : K) :
    ∃ z : Q, ι z = normingShiftedResolvent ι κ v ∧
      ∀ θ : Q, inner ℂ z θ + ((κ^2:ℝ):ℂ)*inner ℂ (ι z) (ι θ) = inner ℂ v (ι θ) := by
  let h := normingShiftFactor ι κ v
  let z := ContinuousLinearMap.adjoint ι h
  have fac : ι z = normingShiftedResolvent ι κ v := DFunLike.congr_fun (normingShiftedResolvent_factor ι κ) v
  have sum : h + κ^2 • ι z = v := by
    rw [fac]
    exact DFunLike.congr_fun (shift_add_resolvent ι κ) v
  refine ⟨z,fac,fun θ => ?_⟩
  rw [show inner ℂ z θ = inner ℂ h (ι θ) from formResolvent_weak ι h θ]
  simpa [inner_add_left,inner_smul_left_eq_star_smul,Algebra.smul_def] using congrArg (fun w => inner ℂ w (ι θ)) sum

end ThermalCrystals.Ground
