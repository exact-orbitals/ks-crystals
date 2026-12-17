import ThermalCrystals.Ground.GenericConormalCoulombTransport

/-! # The commutator of the Cartesian Laplacian with the physical conormal fields -/

noncomputable section
open InnerProductSpace
open scoped ContDiff Laplacian
namespace ThermalCrystals.Ground.ColumnEngine

private abbrev direction (e : Phys) (f : Phys → ℝ) : Phys → ℝ := fun x => fderiv ℝ f x e
private abbrev linearField (A : Phys →L[ℝ] Phys) (f : Phys → ℝ) : Phys → ℝ := fun x => fderiv ℝ f x (A x)

private theorem partial_smooth {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) (e : Phys) :
    ContDiff ℝ ∞ (direction e f) := (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem linearField_smooth {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) (A : Phys →L[ℝ] Phys) :
    ContDiff ℝ ∞ (linearField A f) := (hf.fderiv_right (m := ∞) (by simp)).clm_apply A.contDiff

private theorem partial_linearField (A : Phys →L[ℝ] Phys) {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) (e : Phys) :
    direction e (linearField A f) = linearField A (direction e f)+direction (A e) f := by
  funext x
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  simp only [direction,linearField,Pi.add_apply,fderiv_clm_apply hd A.differentiableAt,
    fderiv_clm_apply hd (differentiableAt_const e),_root_.add_apply,ContinuousLinearMap.comp_apply,
    A.fderiv,add_zero,zero_add]
  have hs := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by norm_num) |>.eq e (A x)
  simpa [add_comm] using congrArg (·+fderiv ℝ f x (A e)) hs

private theorem partial_pair (e v : Phys) {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) :
    direction e (direction v f) = direction v (direction e f) := by
  funext x
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  simp only [direction,fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by norm_num) |>.eq e v

private theorem twice_linearField (A : Phys →L[ℝ] Phys) {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) (e : Phys) :
    direction e (direction e (linearField A f)) = linearField A (direction e (direction e f))+
      (2:ℝ) • direction e (direction (A e) f) := by
  rw [partial_linearField A hf e]
  funext x
  have h₁ := (linearField_smooth (partial_smooth hf e) A).differentiable (by simp) x
  have h₂ := (partial_smooth hf (A e)).differentiable (by simp) x
  change fderiv ℝ (linearField A (direction e f)+direction (A e) f) x e = _
  rw [fderiv_add h₁ h₂,_root_.add_apply]
  change direction e (linearField A (direction e f)) x + direction e (direction (A e) f) x = _
  rw [partial_linearField A (partial_smooth hf e) e,partial_pair (A e) e hf]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

private def e (i : Fin 3) : Phys := EuclideanSpace.single i 1

private theorem lap_sum {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) :
    Δ f = ∑ i : Fin 3, direction (e i) (direction (e i) f) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  funext x
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [direction,iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  rw [fderiv_clm_apply ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x) (differentiableAt_const _)]
  simp [b,e]

private theorem lap_linearField (A : Phys →L[ℝ] Phys) {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) (x : Phys) :
    Δ (linearField A f) x = linearField A (Δ f) x + 2*∑ i, direction (e i) (direction (A (e i)) f) x := by
  rw [lap_sum (linearField_smooth hf A),lap_sum hf,Finset.sum_apply]
  have hdiff (i : Fin 3) : DifferentiableAt ℝ (direction (e i) (direction (e i) f)) x :=
    (partial_smooth (partial_smooth hf _) _).differentiable (by simp) x
  have hh : linearField A (∑ i, direction (e i) (direction (e i) f)) x =
      ∑ i, linearField A (direction (e i) (direction (e i) f)) x := by
    unfold linearField
    rw [fderiv_sum (fun i _ => hdiff i),_root_.sum_apply]
  rw [hh,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => congrFun (twice_linearField A hf (e i)) x

/-- Differentiation by a physical dilation produces the full extra two Laplacians
in the commutator. This is an identity on the smooth test, so it does not impose
a second derivative on the preceding physical column. -/
theorem dilation_laplacian_commutator {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : Phys) :
    Δ (ConormalGenerator.dilation.testDerivative φ) x =
      ConormalGenerator.dilation.testDerivative (Δ φ) x + 2*Δ φ x := by
  have he (f : Phys → ℝ) : ConormalGenerator.dilation.testDerivative f = linearField (ContinuousLinearMap.id ℝ Phys) f :=
    funext (ConormalGenerator.testDerivative_dilation f)
  rw [he,he,lap_linearField _ hφ]
  congr 1
  exact congrArg (2*·) (by simpa only [ContinuousLinearMap.id_apply,Finset.sum_apply] using congrFun (lap_sum hφ).symm x)

/-- Each of the three physical rotations commutes with the Laplacian. The
off-diagonal terms cancel by symmetry of the Cartesian Hessian. -/
theorem rotation_laplacian_commutator (j : Fin 3) {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : Phys) :
    Δ ((ConormalGenerator.rotation j).testDerivative φ) x = (ConormalGenerator.rotation j).testDerivative (Δ φ) x := by
  have he (f : Phys → ℝ) : (ConormalGenerator.rotation j).testDerivative f = linearField (rotationGenerator j) f :=
    funext fun x => (rotation_probe j f x).symm
  rw [he,he,lap_linearField _ hφ]
  suffices hz : (∑ i, direction (e i) (direction (rotationGenerator j (e i)) φ) x) = 0 by rw [hz,mul_zero,add_zero]
  have hneg (v : Phys) : direction (-v) φ = -direction v φ := by funext a; simp [direction]
  have hzero : direction 0 φ = 0 := by funext a; simp [direction]
  have hneg' (v w : Phys) : direction v (-direction w φ) x = -direction v (direction w φ) x := by
    simp [direction,fderiv_neg]
  have hz (v : Phys) : direction v (0 : Phys → ℝ) x = 0 := by simp [direction]
  fin_cases j <;>
    simp [Fin.sum_univ_three,rotationGenerator,e,EuclideanSpace.inner_single_left,PiLp.single_apply,
      angPairA,angPairB,hneg,hzero,hneg',hz,partial_pair (EuclideanSpace.single (0:Fin 3) 1) (EuclideanSpace.single (1:Fin 3) 1) hφ,
      partial_pair (EuclideanSpace.single (0:Fin 3) 1) (EuclideanSpace.single (2:Fin 3) 1) hφ,
      partial_pair (EuclideanSpace.single (1:Fin 3) 1) (EuclideanSpace.single (2:Fin 3) 1) hφ]

def ConormalGenerator.generatorMap : ConormalGenerator → Phys →L[ℝ] Phys
  | .dilation => ContinuousLinearMap.id ℝ Phys
  | .rotation j => rotationGenerator j

theorem ConormalGenerator.testDerivative_eq (V : ConormalGenerator) (φ : Phys → ℝ) (x : Phys) :
    V.testDerivative φ x = fderiv ℝ φ x (V.generatorMap x) := by
  cases V with
  | dilation => exact ConormalGenerator.testDerivative_dilation _ _
  | rotation j => exact (rotation_probe _ _ _).symm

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

theorem ConormalGenerator.testDerivative_mul (V : ConormalGenerator) {φ ψ : Phys → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (x : Phys) :
    V.testDerivative (fun y => φ y*ψ y) x = ψ x*V.testDerivative φ x+φ x*V.testDerivative ψ x := by
  simp only [V.testDerivative_eq,fderiv_fun_mul (hφ.differentiable (by simp) x) (hψ.differentiable (by simp) x),
    _root_.add_apply,_root_.smul_apply,smul_eq_mul]
  ring


end ThermalCrystals.Ground.ColumnEngine
