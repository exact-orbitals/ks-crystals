import ThermalCrystals.Ground.FirstLiftRadialFactor
import ThermalCrystals.Ground.DyadicAssemblyLog

/-! # The normalized Cartesian weak identity on the whole lifted ball -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff
namespace ThermalCrystals.Ground
open DyadicAssembly ColumnEngine

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {R : ℝ} {V B : ℝ → H}

private theorem firstLift_radial_of_log
    (log : HasLogShellDerivativeOn (Iio (Real.log R))
      (fun s => V (Real.exp s)) (fun s => B (Real.exp s))) :
    HasLogShellDerivativeOn (Ioo 0 R) V (fun t => t⁻¹ • B t) := by
  intro φ hd hc hs
  refine Eq.trans ?_ ((radial_derivative_of_log log φ hd hc hs).trans ?_)
  · apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ tsupport (deriv φ)
    · rw [Real.exp_log (hs (tsupport_deriv_subset ht)).1]
    · simp only [image_eq_zero_of_notMem_tsupport ht,zero_smul]
  · apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ tsupport φ
    · rw [Real.exp_log (hs ht).1]
    · simp only [image_eq_zero_of_notMem_tsupport ht,zero_smul]

/-- The two inverse-radius masses pay separately for differentiating the
normalization and the coefficient. The test support may include zero. -/
theorem firstLift_radial_row (d : ℕ) (i : Fin (2*d+3)) (κ : ℝ) (hR : 0 < R)
    (log : HasLogShellDerivativeOn (Iio (Real.log R))
      (fun s => V (Real.exp s)) (fun s => B (Real.exp s))) :
    let P (U : ℝ → H) (x : Space (2*d+3)) := ‖x‖⁻¹ • (‖x‖⁻¹^d • U ‖x‖)
    let b (x : Space (2*d+3)) := cuspDirection i x * cuspGauge κ x
    let u (x : Space (2*d+3)) := cuspGauge κ x • (‖x‖⁻¹^d • V ‖x‖)
    let w (x : Space (2*d+3)) := b x • P B x + (b x * (κ * ‖x‖ - d)) • P V x
    MemLp (P V) 2 (volume.restrict (ball 0 R)) →
    MemLp (P B) 2 (volume.restrict (ball 0 R)) →
    MemLp u 2 (volume.restrict (ball 0 R)) ∧
    MemLp w 2 (volume.restrict (ball 0 R)) ∧
    ∀ φ : Space (2*d+3) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 R →
      (∫ x, fderiv ℝ φ x (EuclideanSpace.single i 1) • u x) = -∫ x, φ x • w x := by
  intro P b u w hv hb
  let μ₀ := (volume : Measure (Space (2*d+3))).restrict (ball 0 R)
  have nz : ∀ᵐ x ∂μ₀, ‖x‖ ≠ 0 :=
    ae_restrict_of_ae (((volume : Measure (Space (2*d+3))).ae_ne 0).mono
      (fun _ hx => norm_ne_zero_iff.mpr hx))
  let A (x : Space (2*d+3)) := ‖x‖⁻¹ • B ‖x‖
  have v0 : MemLp (fun x => V ‖x‖) 2 μ₀ := by
    refine (firstLift_continuous_factor hv (b := fun x => ‖x‖^(d+1)) (by fun_prop)).ae_eq ?_
    filter_upwards [nz] with x hx
    simp only [P,smul_smul]
    rw [show ‖x‖^(d+1) * (‖x‖⁻¹ * ‖x‖⁻¹^d) = 1 by rw [pow_succ,inv_pow]; field_simp,one_smul]
  have b0 : MemLp A 2 μ₀ := by
    refine (firstLift_continuous_factor hb (b := fun x => ‖x‖^d) (by fun_prop)).ae_eq ?_
    filter_upwards [nz] with x hx
    simp only [P,A,smul_smul]
    rw [show ‖x‖^d * (‖x‖⁻¹ * ‖x‖⁻¹^d) = ‖x‖⁻¹ by rw [inv_pow]; field_simp]
  have base : PartialOn R i (fun x => V ‖x‖) (fun x => cuspDirection i x • A x) := by
    intro φ hd hc hs h0
    have eqn := radial_weak_on_ball (2*d+2) hR (V := V) (B := fun t => t⁻¹ • B t)
      v0 b0 (firstLift_radial_of_log log) hd hc hs h0 (EuclideanSpace.single i 1)
    simpa [A,cuspDirection,PiLp.single_apply] using eqn
  let F (x : Space (2*d+3)) := cuspGauge κ x * ‖x‖⁻¹^d
  let dF (x : Space (2*d+3)) := (b x * (κ * ‖x‖ - d)) * (‖x‖⁻¹ * ‖x‖⁻¹^d)
  have reg (x : Space (2*d+3)) (hx : x ≠ 0) : ContDiffAt ℝ ∞ F x := by
    have hn : ContDiffAt ℝ ∞ (fun z : Space (2*d+3) => ‖z‖) x := contDiffAt_id.norm ℝ hx
    have hi : ContDiffAt ℝ ∞ (fun z : Space (2*d+3) => ‖z‖⁻¹) x :=
      hn.inv (norm_ne_zero_iff.mpr hx)
    have hg : ContDiffAt ℝ ∞ (cuspGauge κ) x := (contDiffAt_const.mul hn).exp
    exact hg.mul (hi.pow d)
  have uv : MemLp (fun x => F x • V ‖x‖) 2 μ₀ := by
    refine (firstLift_continuous_factor hv (b := fun x => cuspGauge κ x * ‖x‖)
      (by unfold cuspGauge; fun_prop)).ae_eq ?_
    filter_upwards [nz] with x hx
    simp only [P,F,smul_smul]
    congr 1
    field_simp
  have ev : MemLp (fun x => dF x • V ‖x‖) 2 μ₀ := by
    refine (firstLift_direction_factor i (firstLift_continuous_factor hv
      (b := fun x => cuspGauge κ x * (κ * ‖x‖ - d)) (by unfold cuspGauge; fun_prop))).ae_eq ?_
    filter_upwards with x
    simp only [P,dF,b,smul_smul]
    congr 1
    ring
  have wb : MemLp (fun x => F x • (cuspDirection i x • A x)) 2 μ₀ := by
    refine (firstLift_direction_factor i (firstLift_continuous_factor hb
      (b := cuspGauge κ) (by unfold cuspGauge; fun_prop))).ae_eq ?_
    filter_upwards with x
    simp only [P,F,A,smul_smul]
    congr 1
    ring
  have U : (fun x => F x • V ‖x‖) = u := by funext x; simp only [F,u,smul_smul]
  have W : (fun x => dF x • V ‖x‖ + F x • (cuspDirection i x • A x)) = w := by
    funext x
    refine (add_comm _ _).trans ?_
    apply congrArg₂ (· + ·)
    · simp only [F,A,b,P,smul_smul]
      congr 1
      ring
    · simp only [dF,P,smul_smul]
  have weak := firstLift_punctured_product base F dF reg
    (firstLift_radial_factor_derivative κ d i) uv ev wb
  have mw : MemLp (fun x => dF x • V ‖x‖ + F x • (cuspDirection i x • A x)) 2 μ₀ := ev.add wb
  rw [U,W] at weak
  rw [U] at uv
  rw [W] at mw
  exact ⟨uv,mw,firstLift_across_zero (by omega) hR uv mw weak⟩

end ThermalCrystals.Ground