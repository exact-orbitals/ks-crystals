module

public import ThermalCrystals.Ground.ConormalCoulombTransport
public import ThermalCrystals.EuclideanCalculus

/-! # The commutator of the Cartesian Laplacian with the physical conormal fields -/

@[expose] public noncomputable section
open InnerProductSpace
open scoped ContDiff Laplacian
namespace ThermalCrystals.Ground.ColumnRegularity

/-- The directional derivative along the linear vector field A x. -/
private abbrev linearField (A : Phys →L[ℝ] Phys) (f : Phys → ℝ) : Phys → ℝ := fun x => fderiv ℝ f x (A x)

theorem directionalDeriv_smooth {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) (e : Phys) :
    ContDiff ℝ ∞ (directionalDeriv e f) := (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem linearField_smooth {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) (A : Phys →L[ℝ] Phys) :
    ContDiff ℝ ∞ (linearField A f) := (hf.fderiv_right (m := ∞) (by simp)).clm_apply A.contDiff

private theorem partial_linearField (A : Phys →L[ℝ] Phys) {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) (e : Phys) :
    directionalDeriv e (linearField A f) = linearField A (directionalDeriv e f)+directionalDeriv (A e) f := by
  funext x
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  simp only [directionalDeriv,linearField,Pi.add_apply,fderiv_clm_apply hd A.differentiableAt,
    fderiv_clm_apply hd (differentiableAt_const e),_root_.add_apply,ContinuousLinearMap.comp_apply,
    A.fderiv]
  have hs := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by norm_num) |>.eq e (A x)
  simpa [add_comm] using congrArg (·+fderiv ℝ f x (A e)) hs

private theorem partial_pair (e v : Phys) {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) :
    directionalDeriv e (directionalDeriv v f) = directionalDeriv v (directionalDeriv e f) := by
  funext x
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  simp only [directionalDeriv,fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by norm_num) |>.eq e v

private theorem twice_linearField (A : Phys →L[ℝ] Phys) {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) (e : Phys) :
    directionalDeriv e (directionalDeriv e (linearField A f)) = linearField A (directionalDeriv e (directionalDeriv e f))+
      (2:ℝ) • directionalDeriv e (directionalDeriv (A e) f) := by
  rw [partial_linearField A hf e]
  funext x
  have h₁ := (linearField_smooth (directionalDeriv_smooth hf e) A).differentiable (by simp) x
  have h₂ := (directionalDeriv_smooth hf (A e)).differentiable (by simp) x
  change fderiv ℝ (linearField A (directionalDeriv e f)+directionalDeriv (A e) f) x e = _
  rw [fderiv_add h₁ h₂,_root_.add_apply]
  change directionalDeriv e (linearField A (directionalDeriv e f)) x + directionalDeriv e (directionalDeriv (A e) f) x = _
  rw [partial_linearField A (directionalDeriv_smooth hf e) e,partial_pair (A e) e hf]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem laplacian_eq_sum_directional {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) :
    Δ f = ∑ i : Fin 3, directionalDeriv (axisVec i) (directionalDeriv (axisVec i) f) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  funext x
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [directionalDeriv,iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  rw [fderiv_clm_apply ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x) (differentiableAt_const _)]
  simp [b,axisVec]

private theorem lap_linearField (A : Phys →L[ℝ] Phys) {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) (x : Phys) :
    Δ (linearField A f) x = linearField A (Δ f) x + 2*∑ i, directionalDeriv (axisVec i) (directionalDeriv (A (axisVec i)) f) x := by
  rw [laplacian_eq_sum_directional (linearField_smooth hf A),laplacian_eq_sum_directional hf,Finset.sum_apply]
  have hdiff (i : Fin 3) : DifferentiableAt ℝ (directionalDeriv (axisVec i) (directionalDeriv (axisVec i) f)) x :=
    (directionalDeriv_smooth (directionalDeriv_smooth hf _) _).differentiable (by simp) x
  have hh : linearField A (∑ i, directionalDeriv (axisVec i) (directionalDeriv (axisVec i) f)) x =
      ∑ i, linearField A (directionalDeriv (axisVec i) (directionalDeriv (axisVec i) f)) x := by
    unfold linearField
    rw [fderiv_sum (fun i _ => hdiff i),_root_.sum_apply]
  rw [hh,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => congrFun (twice_linearField A hf (axisVec i)) x

/-- Differentiation by a physical dilation produces the full extra two Laplacians
in the commutator. This is an identity on the smooth test, so it does not impose
a second derivative on the preceding column. -/
theorem dilation_laplacian_commutator {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : Phys) :
    Δ (ConormalGenerator.dilation.testDerivative φ) x =
      ConormalGenerator.dilation.testDerivative (Δ φ) x + 2*Δ φ x := by
  have he (f : Phys → ℝ) : ConormalGenerator.dilation.testDerivative f = linearField (ContinuousLinearMap.id ℝ Phys) f :=
    funext (ConormalGenerator.testDerivative_dilation f)
  rw [he,he,lap_linearField _ hφ]
  congr 1
  exact congrArg (2*·) (by simpa only [ContinuousLinearMap.id_apply,Finset.sum_apply] using congrFun (laplacian_eq_sum_directional hφ).symm x)

/-- Each of the three physical rotations commutes with the Laplacian. The
off-diagonal terms cancel by symmetry of the Cartesian Hessian. -/
theorem rotation_laplacian_commutator (j : Fin 3) {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : Phys) :
    Δ ((ConormalGenerator.rotation j).testDerivative φ) x = (ConormalGenerator.rotation j).testDerivative (Δ φ) x := by
  have he (f : Phys → ℝ) : (ConormalGenerator.rotation j).testDerivative f = linearField (rotationGenerator j) f :=
    funext fun x => (rotation_testVector j f x).symm
  rw [he,he,lap_linearField _ hφ]
  suffices hz : (∑ i, directionalDeriv (axisVec i) (directionalDeriv (rotationGenerator j (axisVec i)) φ) x) = 0 by rw [hz,mul_zero,add_zero]
  have hneg (v : Phys) : directionalDeriv (-v) φ = -directionalDeriv v φ := by funext a; simp [directionalDeriv]
  have hzero : directionalDeriv 0 φ = 0 := by funext a; simp [directionalDeriv]
  have hneg' (v w : Phys) : directionalDeriv v (-directionalDeriv w φ) x = -directionalDeriv v (directionalDeriv w φ) x := by
    simp [directionalDeriv,fderiv_neg]
  have hz (v : Phys) : directionalDeriv v (0 : Phys → ℝ) x = 0 := by simp [directionalDeriv]
  fin_cases j <;>
    simp [Fin.sum_univ_three,rotationGenerator,axisVec,EuclideanSpace.inner_single_left,PiLp.single_apply,
      angPairA,angPairB,hneg,hzero,hneg',hz,partial_pair (EuclideanSpace.single (0:Fin 3) 1) (EuclideanSpace.single (1:Fin 3) 1) hφ,
      partial_pair (EuclideanSpace.single (0:Fin 3) 1) (EuclideanSpace.single (2:Fin 3) 1) hφ,
      partial_pair (EuclideanSpace.single (1:Fin 3) 1) (EuclideanSpace.single (2:Fin 3) 1) hφ]

/-- The linear map giving the dilation or rotation vector field. -/
def ConormalGenerator.generatorMap : ConormalGenerator → Phys →L[ℝ] Phys
  | .dilation => ContinuousLinearMap.id ℝ Phys
  | .rotation j => rotationGenerator j

theorem ConormalGenerator.testDerivative_eq (V : ConormalGenerator) (φ : Phys → ℝ) (x : Phys) :
    V.testDerivative φ x = fderiv ℝ φ x (V.generatorMap x) := by
  cases V with
  | dilation => exact ConormalGenerator.testDerivative_dilation _ _
  | rotation j => exact (rotation_testVector _ _ _).symm

theorem ConormalGenerator.testDerivative_smooth (V : ConormalGenerator) {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (V.testDerivative φ) := by
  rw [funext (V.testDerivative_eq φ)]
  exact linearField_smooth hφ V.generatorMap

theorem ConormalGenerator.testDerivative_support (V : ConormalGenerator) (φ : Phys → ℝ) :
    tsupport (V.testDerivative φ) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra h
  exact hx (by rw [V.testDerivative_eq,fderiv_of_notMem_tsupport ℝ h]; rfl)

/-- The conormal test derivative satisfies the Leibniz rule. -/
theorem ConormalGenerator.testDerivative_mul (V : ConormalGenerator) {φ ψ : Phys → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (x : Phys) :
    V.testDerivative (fun y => φ y*ψ y) x = ψ x*V.testDerivative φ x+φ x*V.testDerivative ψ x := by
  simp only [V.testDerivative_eq,fderiv_fun_mul (hφ.differentiable (by simp) x) (hψ.differentiable (by simp) x),
    _root_.add_apply,_root_.smul_apply,smul_eq_mul]
  ring

end ThermalCrystals.Ground.ColumnRegularity
