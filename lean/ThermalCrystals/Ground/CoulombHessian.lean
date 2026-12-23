module

public import ThermalCrystals.Ground.CoulombPoleDerivative
public import ThermalCrystals.EuclideanCalculus

/-!
# The Hessian of the Coulomb potential

`∇²(1/|x|) = |x|⁻³ (3 P - 1)`, where `P` is the projection onto the line through `x`. Its inverse
is `|x|³ (3/2 P - 1)`.
-/

@[expose] public noncomputable section

open Filter
open scoped ContDiff Topology InnerProductSpace

namespace ThermalCrystals.Ground

/-- The matrix of second derivatives of `f` at `x`. -/
def cartesianHessian (f : Phys → ℝ) (x : Phys) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => fderiv ℝ (fun z => fderiv ℝ f z (EuclideanSpace.single j 1))
    x (EuclideanSpace.single i 1)

/-- Orthogonal projection onto the line through `x`. -/
def lineProjection (x : Phys) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => x i * x j / ‖x‖ ^ 2

private theorem radial_sq {x : Phys} (hx : x ≠ 0) :
    lineProjection x * lineProjection x = lineProjection x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  ext i j
  rw [Matrix.mul_apply]
  simp only [lineProjection, Matrix.of_apply]
  calc
    _ = ∑ k, (x i * x j / ‖x‖ ^ 4) * (x k) ^ 2 := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
      field_simp

private theorem line_fderiv {f : Phys → ℝ} {x : Phys} (hf : DifferentiableAt ℝ f x) (u : Phys) :
    HasDerivAt (fun t : ℝ => f (x + t • u)) (fderiv ℝ f x u) 0 := by
  have hl : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)

private theorem bare_grad {x : Phys} (hx : x ≠ 0) (v : Phys) :
    fderiv ℝ (fun y : Phys => ‖y‖⁻¹) x v = -⟪x, v⟫_ℝ * (‖x‖⁻¹) ^ 3 := by
  have hd := (contDiffAt_inv_norm hx).differentiableAt (by simp)
  rw [(line_fderiv hd v).unique (hasDerivAt_inv_norm_line hx v), div_eq_mul_inv, inv_pow]

private theorem bare_second {x : Phys} (hx : x ≠ 0) (u v : Phys) :
    fderiv ℝ (fun z => fderiv ℝ (fun y : Phys => ‖y‖⁻¹) z v) x u =
      (‖x‖ ^ 3)⁻¹ * (3 * (⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ / ‖x‖ ^ 2) - ⟪u, v⟫_ℝ) := by
  have hD :=
    ((contDiffAt_inv_norm hx).fderiv_right (m := 1) (by simp)).differentiableAt (by norm_num)
  have hd := (ContinuousLinearMap.apply ℝ ℝ v).differentiableAt.comp x hD
  have hl : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have hi := hl.inner ℝ (hasDerivAt_const (0 : ℝ) v)
  have hp := hi.neg.fun_mul ((hasDerivAt_inv_norm_line hx u).fun_pow 3)
  have he : (fun t : ℝ => fderiv ℝ (fun y : Phys => ‖y‖⁻¹) (x + t • u) v) =ᶠ[𝓝 0]
      fun t => -⟪x + t • u, v⟫_ℝ * (‖x + t • u‖⁻¹) ^ 3 := by
    have hlim : Tendsto (fun t : ℝ => x + t • u) (𝓝 0) (𝓝 x) := by
      simpa using hl.continuousAt.tendsto
    have hne : ∀ᶠ y in 𝓝 x, y ≠ (0 : Phys) := isOpen_ne.mem_nhds hx
    filter_upwards [hlim.eventually hne] with t ht
    exact bare_grad ht v
  have h := (line_fderiv hd u).unique (hp.congr_of_eventuallyEq he)
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  refine h.trans ?_
  simp only [zero_smul, add_zero, inner_zero_right, Nat.cast_ofNat]
  norm_num
  field_simp
  ring

/-- The Hessian of `1/|x|` is `|x|⁻³ (3 P - 1)`, with eigenvalue `2/|x|³` along `x` and `-1/|x|³`
across. -/
theorem inv_norm_hessian_eq {x : Phys} (hx : x ≠ 0) :
    cartesianHessian (fun y => ‖y‖⁻¹) x =
      (‖x‖ ^ 3)⁻¹ • ((3 : ℝ) • lineProjection x - 1) := by
  ext i j
  simp only [cartesianHessian, Matrix.of_apply, bare_second hx, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, lineProjection]
  simp only [EuclideanSpace.inner_single_right]
  simp [EuclideanSpace.single, PiLp.single_apply, eq_comm]

/-- The matrix `|x|³ (3/2 P - 1)` is a left inverse of the Hessian of `1/|x|`. -/
theorem coulombHessian_leftInverse {x : Phys} (hx : x ≠ 0) :
    (‖x‖ ^ 3 • (((3 / 2 : ℝ) • lineProjection x) - 1)) *
      cartesianHessian (fun y => ‖y‖⁻¹) x = 1 := by
  have hn : ‖x‖ ^ 3 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  rw [inv_norm_hessian_eq hx, smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_inv_cancel₀ hn, one_smul, sub_mul, one_mul, mul_sub, mul_one,
    smul_mul_assoc, mul_smul_comm, radial_sq hx]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

end ThermalCrystals.Ground
