module

public import ThermalCrystals.Ground.ExplicitSolutionCoefficients
public import ThermalCrystals.Defs

/-! # The Laplacian of a radial function times an affine function -/

@[expose] public noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped ContDiff Laplacian Topology
namespace ThermalCrystals.Ground.FactorizedCorner
/-- The function `g(‖x‖²) (a + l x)`: a radial function times an affine function. -/
def radialAffine {n : ℕ} (g : ℝ → ℝ) (a : ℝ) (l : Euclid n →L[ℝ] ℝ) (x : Euclid n) :=
  g (‖x‖^2) * (a+l x)

private theorem radialAffine_first {n : ℕ} {g dg : ℝ → ℝ} (a : ℝ) (l : Euclid n →L[ℝ] ℝ)
    {x : Euclid n} (hd : HasDerivAt g (dg (‖x‖^2)) (‖x‖^2)) (v : Euclid n) :
    fderiv ℝ (radialAffine g a l) x v =
      g (‖x‖^2)*l v + (a+l x)*(dg (‖x‖^2)*(2*inner ℝ x v)) := by
  have d := (hd.hasFDerivAt.comp x (hasStrictFDerivAt_norm_sq x).hasFDerivAt).mul
    (l.hasFDerivAt.const_add a)
  change fderiv ℝ (fun z => g (‖z‖^2)*(a+l z)) x v = _
  exact (congrArg (fun T : Euclid n →L[ℝ] ℝ => T v) d.fderiv).trans (by simp [smul_eq_mul]; ring_nf; simp)

private theorem radialAffine_hessian {n : ℕ} {g dg ddg : ℝ → ℝ} (a : ℝ) (l : Euclid n →L[ℝ] ℝ)
    {x : Euclid n} (hx : x ≠ 0) (v : Euclid n)
    (reg : ContDiffAt ℝ 2 g (‖x‖^2)) (h1 : ∀ s > 0, HasDerivAt g (dg s) s)
    (h2 : HasDerivAt dg (ddg (‖x‖^2)) (‖x‖^2)) :
    iteratedFDeriv ℝ 2 (radialAffine g a l) x ![v,v] =
      (4*ddg (‖x‖^2)*(inner ℝ x v)^2+2*dg (‖x‖^2)*‖v‖^2)*(a+l x) +
      4*dg (‖x‖^2)*inner ℝ x v*l v := by
  let f := radialAffine g a l
  have pos := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have rs := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have gc := (h1 _ pos).hasFDerivAt.comp x rs
  have dc := h2.hasFDerivAt.comp x rs
  let iv : Euclid n →L[ℝ] ℝ := innerSL ℝ v
  have form := (gc.mul_const (l v)).add ((l.hasFDerivAt.const_add a).mul
    (dc.mul (iv.hasFDerivAt.const_mul 2)))
  have eqn : (fun z => fderiv ℝ f z v) =ᶠ[𝓝 x]
      (fun z => g (‖z‖^2)*l v + (a+l z)*(dg (‖z‖^2)*(2*iv z))) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show x ∈ ({0} : Set (Euclid n))ᶜ from hx)] with z hz
    exact (radialAffine_first a l (h1 _ (sq_pos_of_pos (norm_pos_iff.mpr hz))) v).trans
      (by rw [show iv z = inner ℝ z v from real_inner_comm z v])
  have calcD := form.congr_of_eventuallyEq eqn
  have F2 : ContDiffAt ℝ 2 f x := (reg.comp x (contDiff_norm_sq ℝ).contDiffAt).mul
    (contDiffAt_const.add l.contDiff.contDiffAt)
  have F1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (F2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have ev := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x F1.hasFDerivAt
  have e := congrArg (fun T : Euclid n →L[ℝ] ℝ => T v) (ev.unique calcD)
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  change fderiv ℝ (fderiv ℝ f) x v v = _
  refine e.trans ?_
  simp [iv,smul_eq_mul,real_inner_comm v x]
  ring

/-- The Laplacian of `g(‖x‖²) (a + l x)` away from the origin, in every dimension. -/
theorem laplacian_radialAffine {n : ℕ} {g dg ddg : ℝ → ℝ} (a : ℝ) (l : Euclid n →L[ℝ] ℝ)
    {x : Euclid n} (hx : x ≠ 0)
    (reg : ContDiffAt ℝ 2 g (‖x‖^2)) (h1 : ∀ s > 0, HasDerivAt g (dg s) s)
    (h2 : HasDerivAt dg (ddg (‖x‖^2)) (‖x‖^2)) :
    (Δ (radialAffine g a l)) x =
      (4*‖x‖^2*ddg (‖x‖^2) + 2*n*dg (‖x‖^2))*(a+l x) + 4*dg (‖x‖^2)*l x := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  change (∑ i, iteratedFDeriv ℝ 2 (radialAffine g a l) x ![e i,e i]) = _
  simp_rw [radialAffine_hessian a l hx _ reg h1 h2]
  have proj : ∑ i, inner ℝ x (e i)*l (e i) = l x := by
    have h := congrArg l (e.sum_repr' x)
    simpa only [map_sum,map_smul,smul_eq_mul,real_inner_comm _ x] using h
  have normsum := e.sum_sq_inner_left x
  simp_rw [e.norm_eq_one,one_pow,mul_one,Finset.sum_add_distrib,← Finset.sum_mul]
  simp_rw [Finset.sum_add_distrib,← Finset.mul_sum,mul_assoc (4*_) _ (l _)]
  simp [← Finset.mul_sum,proj,normsum]
  ring_nf; simp

end ThermalCrystals.Ground.FactorizedCorner
