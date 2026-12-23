module

public import ThermalCrystals.Ground.AxisBootstrapHarmonic
public import ThermalCrystals.Ground.AxisBootstrapRadialPolynomial

/-! # The joint Laplacian of a squared-tag-radius polynomial -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.AxisBootstrap

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Laplacian in a single Euclidean factor. -/
def partialLaplacian {j : ℕ} (b : Dim j → E) (y : Dim j) : E :=
  ∑ i, fderiv ℝ (fun w => fderiv ℝ b w (EuclideanSpace.basisFun _ ℝ i)) y (EuclideanSpace.basisFun _ ℝ i)

private theorem first_product {A : Dim (2*d+1) → ℝ} {b : Dim 1 → E} (hA : ContDiff ℝ ∞ A)
    (hb : ContDiff ℝ ∞ b) (z : Chart d) (v : Dim (2*d+1)) :
    fderiv ℝ (fun p : Chart d => A p.1 • b p.2) z (v,0) = fderiv ℝ A z.1 v • b z.2 := by
  have HA := ((hA.differentiable (by simp) z.1).hasFDerivAt.comp z (hasFDerivAt_fst))
  have HB := ((hb.differentiable (by simp) z.2).hasFDerivAt.comp z (hasFDerivAt_snd))
  have H := (HA.smul HB).fderiv
  change fderiv ℝ (fun p : Chart d => A p.1 • b p.2) z = _ at H
  rw [H]
  simp

private theorem second_product {A : Dim (2*d+1) → ℝ} {b : Dim 1 → E} (hA : ContDiff ℝ ∞ A)
    (hb : ContDiff ℝ ∞ b) (z : Chart d) (v : Dim 1) :
    fderiv ℝ (fun p : Chart d => A p.1 • b p.2) z (0,v) = A z.1 • fderiv ℝ b z.2 v := by
  have HA := ((hA.differentiable (by simp) z.1).hasFDerivAt.comp z (hasFDerivAt_fst))
  have HB := ((hb.differentiable (by simp) z.2).hasFDerivAt.comp z (hasFDerivAt_snd))
  have H := (HA.smul HB).fderiv
  change fderiv ℝ (fun p : Chart d => A p.1 • b p.2) z = _ at H
  rw [H]
  simp

theorem cartesianLaplacian_separated {A : Dim (2*d+1) → ℝ} {b : Dim 1 → E} (hA : ContDiff ℝ ∞ A)
    (hb : ContDiff ℝ ∞ b) (z : Chart d) :
    cartesianLaplacian (fun p : Chart d => A p.1 • b p.2) z =
      partialLaplacian A z.1 • b z.2 + A z.1 • partialLaplacian b z.2 := by
  have DA (v : Dim (2*d+1)) : ContDiff ℝ ∞ (fun w => fderiv ℝ A w v) :=
    (hA.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have Db (v : Dim 1) : ContDiff ℝ ∞ (fun w => fderiv ℝ b w v) :=
    (hb.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  simp only [cartesianLaplacian,Fintype.sum_sum_type,axis,first_product hA hb,first_product (DA _) hb,
    second_product hA hb,second_product hA (Db _),partialLaplacian,Finset.sum_smul,Finset.smul_sum]

private theorem powerFirst {j : ℕ} (a : ℕ) (v x : Dim j) :
    fderiv ℝ (fun p : Dim j => (‖p‖^2)^a) x v = ((a:ℝ)*(‖x‖^2)^(a-1)*2)*inner ℝ x v := by
  have H := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.pow a).fderiv
  change fderiv ℝ (fun p : Dim j => (‖p‖^2)^a) x = _ at H
  rw [H]
  simp [smul_eq_mul]
  ring

private theorem powerSecond {j : ℕ} (a : ℕ) (v x : Dim j) :
    fderiv ℝ (fun y => fderiv ℝ (fun p : Dim j => (‖p‖^2)^a) y v) x v =
      4*(a:ℝ)*(a-1:ℕ)*(‖x‖^2)^(a-1-1)*(inner ℝ x v)^2 +
      2*(a:ℝ)*(‖x‖^2)^(a-1)*inner ℝ v v := by
  simp only [powerFirst]
  let A (y : Dim j) := (‖y‖^2)^(a-1)
  let B := innerSL ℝ v
  have hA : DifferentiableAt ℝ A x := (((contDiff_norm_sq ℝ).pow (a-1) : ContDiff ℝ ∞ A).differentiable (by simp) x)
  have H := ((((hA.hasFDerivAt.const_mul (a:ℝ)).mul_const (2:ℝ)).mul (B.hasFDerivAt (x := x)))).fderiv
  have eqB (y : Dim j) : inner ℝ y v = B y := real_inner_comm _ _
  simp_rw [eqB]
  change fderiv ℝ (fun y => (a:ℝ)*A y*2*B y) x v = _
  change fderiv ℝ (fun y => (a:ℝ)*A y*2*B y) x = _ at H
  rw [H]
  simp only [add_apply,smul_apply,smul_eq_mul,A,powerFirst,B,innerSL_apply_apply]
  rw [real_inner_comm v x]
  ring

/-- The tag-space Laplacian lowers a positive power by one with its exact
dimension-dependent coefficient. -/
theorem partialLaplacian_power {j : ℕ} (a : ℕ) (x : Dim j) :
    partialLaplacian (fun p : Dim j => (‖p‖^2)^a) x =
      (2*(a:ℝ)*(2*(a-1:ℕ)+(j+2:ℕ))) * (‖x‖^2)^(a-1) := by
  have hi (i : Fin (j+2)) : inner ℝ (EuclideanSpace.basisFun _ ℝ i) (EuclideanSpace.basisFun _ ℝ i)=1 := by simp
  simp only [partialLaplacian,powerSecond,hi,mul_one,Finset.sum_add_distrib,← Finset.mul_sum,
    (EuclideanSpace.basisFun _ ℝ).sum_sq_inner_left,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rcases a with _ | _ | a
  · simp
  · push_cast; ring
  · simp only [Nat.add_one_sub_one,pow_succ]
    push_cast
    ring

/-- The Cartesian Laplacian distributes over finite sums of smooth functions. -/
theorem cartesianLaplacian_sum {ι : Type*} (s : Finset ι) (F : ι → Chart d → E)
    (hs : ∀ i∈s, ContDiff ℝ ∞ (F i)) (z : Chart d) :
    cartesianLaplacian (fun x => ∑ i∈s, F i x) z = ∑ i∈s, cartesianLaplacian (F i) z := by
  simp only [cartesianLaplacian,fderiv_fun_sum (fun i hi => (hs i hi).differentiable (by simp) _),
    sum_apply,fderiv_fun_sum (fun i hi => (smooth_direction (hs i hi) _).differentiable (by simp) _)]
  exact Finset.sum_comm

end ThermalCrystals.Ground.AxisBootstrap
