import ThermalCrystals.Ground.HarmonicGrowthKernel

/-! # Vanishing radial flux of an entire harmonic function -/

noncomputable section
open MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Laplacian
namespace ThermalCrystals.Ground.HarmonicGrowth

private def affine {n : ℕ} (c : Space n) (t : ℝ) (x : Space n) := c + t • x

private theorem affine_hasFDerivAt {n : ℕ} (c : Space n) (t : ℝ) (x : Space n) :
    HasFDerivAt (affine c t) (t • ContinuousLinearMap.id ℝ (Space n)) x :=
  ((hasFDerivAt_id x).const_smul t).const_add c

private theorem eval_hessian {n : ℕ} {u : Space n → ℝ} (hu : ContDiff ℝ 2 u)
    (c v : Space n) (t : ℝ) :
    let g := fun x => fderiv ℝ u (affine c t x) v
    ContDiff ℝ 1 g ∧ ∀ x, fderiv ℝ g x v =
      t * iteratedFDeriv ℝ 2 u (affine c t x) ![v,v] := by
  let ev := ContinuousLinearMap.apply ℝ ℝ v
  have df : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have af : ContDiff ℝ 1 (affine c t) := by unfold affine; fun_prop
  refine ⟨ev.contDiff.comp (df.comp af),fun x => ?_⟩
  have h := ev.hasFDerivAt.comp x (((df.differentiable_one (affine c t x)).hasFDerivAt).comp x
    (affine_hasFDerivAt c t x))
  rw [show fderiv ℝ (fun x => fderiv ℝ u (affine c t x) v) x =
    ev.comp ((fderiv ℝ (fderiv ℝ u) (affine c t x)).comp (t • ContinuousLinearMap.id ℝ (Space n))) from h.fderiv]
  simp [ev,iteratedFDeriv_two_apply,smul_eq_mul]

/-- For any centre and scale, the integral of the radial derivative against the compact
weight vanishes. The weak integration by parts uses the exact Laplacian in dimension n. -/
theorem harmonic_weighted_flux {n : ℕ} {u : Space n → ℝ} (hu : ContDiff ℝ 2 u)
    (hl : ∀ x, (Δ u) x = 0) (c : Space n) (t : ℝ) :
    (∫ x, weight x * fderiv ℝ u (c+t • x) x) = 0 := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let g (i : Fin n) (x : Space n) := fderiv ℝ u (affine c t x) (e i)
  let A (i : Fin n) (x : Space n) := flux x * fderiv ℝ (g i) x (e i)
  let B (i : Fin n) (x : Space n) := fderiv ℝ flux x (e i) * g i x
  have fd : Differentiable ℝ (@flux n) := flux_differentiable
  have g1 (i) : ContDiff ℝ 1 (g i) := (eval_hessian hu c (e i) t).1
  have g2 (i x) := (eval_hessian hu c (e i) t).2 x
  have ai (i) : Integrable (A i) := (fd.continuous.mul
    (((g1 i).continuous_fderiv (by norm_num)).clm_apply continuous_const)).integrable_of_hasCompactSupport
    (compact_flux.mul_right)
  have bi (i) : Integrable (B i) := by
    have eqn : B i = fun x => -2 * weight x * inner ℝ x (e i) * g i x := by
      funext x; dsimp only [B]; rw [flux_fderiv]
    rw [eqn]
    exact (((continuous_const.mul smooth_weight.continuous).mul (continuous_id.inner continuous_const)).mul
      (g1 i).continuous).integrable_of_hasCompactSupport ((compact_weight.mul_left.mul_right).mul_right)
  have byparts (i) : (∫ x, A i x) = -∫ x, B i x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (bi i) (ai i)
      ((fd.continuous.mul (g1 i).continuous).integrable_of_hasCompactSupport compact_flux.mul_right)
      (fun x _ => fd x) (fun x _ => (g1 i).differentiable_one x)
  have asum (x : Space n) : ∑ i, A i x = 0 := by
    simp only [A]; rw [← Finset.mul_sum]
    simp_rw [show ∀ i, fderiv ℝ (g i) x (e i) =
      t * iteratedFDeriv ℝ 2 u (affine c t x) ![e i,e i] from fun i => g2 i x]
    rw [← Finset.mul_sum,← congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u e) _,
      hl,mul_zero,mul_zero]
  have bsum (x : Space n) : ∑ i, B i x = -2 * (weight x * fderiv ℝ u (c+t • x) x) := by
    have repr := congrArg (fderiv ℝ u (c+t • x)) (e.sum_repr' x)
    simp only [map_sum,map_smul,smul_eq_mul] at repr
    simp only [B,g,affine,flux_fderiv]
    calc _ = (-2 * weight x) * (∑ i, inner ℝ (e i) x * fderiv ℝ u (c+t • x) (e i)) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl
              intro i _; rw [real_inner_comm x (e i)]; ring
         _ = _ := by rw [repr]; ring
  have H : (∫ x, ∑ i, A i x) = -∫ x, ∑ i, B i x := by
    rw [integral_finsetSum _ (fun i _ => ai i),integral_finsetSum _ (fun i _ => bi i)]
    simp_rw [byparts,Finset.sum_neg_distrib]
  simp_rw [asum,bsum] at H
  rw [integral_zero,integral_const_mul] at H
  linarith

end ThermalCrystals.Ground.HarmonicGrowth
