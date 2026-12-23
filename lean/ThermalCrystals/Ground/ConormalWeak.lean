module

public import ThermalCrystals.Ground.AngularProjectionsH1

/-! # Weak conormal derivatives of the column -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ThermalCrystals.Ground.ColumnRegularity

/-- The four first-order real vector fields on the tagged x-chart. -/
inductive ConormalGenerator
  | dilation
  | rotation (j : Fin 3)
  deriving DecidableEq

namespace ConormalGenerator

/-- Cartesian coefficient of a conormal vector field; the three rotations use the same
coordinate orientations as the angular momentum test identities. -/
def coeff : ConormalGenerator → Fin 3 → Phys →L[ℝ] ℝ
  | .dilation, i => EuclideanSpace.proj i
  | .rotation j, i =>
      if i = angPairB j then EuclideanSpace.proj (angPairA j)
      else if i = angPairA j then -(EuclideanSpace.proj (angPairB j)) else 0

/-- The divergence of the linear conormal vector field. -/
def div (V : ConormalGenerator) : ℝ := ∑ i, V.coeff i (EuclideanSpace.single i (1:ℝ))

@[simp] theorem div_dilation : dilation.div = 3 := by
  simp [div,coeff,EuclideanSpace.proj]

@[simp] theorem div_rotation (j : Fin 3) : (rotation j).div = 0 := by
  have hterm (i : Fin 3) : (rotation j).coeff i (EuclideanSpace.single i (1:ℝ)) = 0 := by
    by_cases hb : i=angPairB j
    · subst i
      simp [coeff,EuclideanSpace.proj,angPairA_ne_angPairB j]
    · by_cases ha : i=angPairA j
      · subst i
        simp [coeff,EuclideanSpace.proj,hb,(angPairA_ne_angPairB j).symm]
      · simp [coeff,hb,ha]
  simp [div,hterm]

/-- The conormal derivative of a scalar test. -/
def testDerivative (V : ConormalGenerator) (φ : Phys → ℝ) (x : Phys) : ℝ :=
  ∑ j, (V.coeff j x)*fderiv ℝ φ x (EuclideanSpace.single j (1:ℝ))

theorem testDerivative_dilation (φ : Phys → ℝ) (x : Phys) : dilation.testDerivative φ x = fderiv ℝ φ x x := by
  let e (i : Fin 3) := EuclideanSpace.single i (1:ℝ)
  have h : x = ∑ i, x i • e i := by simpa [e] using ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x).symm
  conv_rhs => arg 2; rw [h]
  simp [testDerivative,coeff,EuclideanSpace.proj,e,map_sum]

theorem testDerivative_rotation (j : Fin 3) (φ : Phys → ℝ) (x : Phys) :
    (rotation j).testDerivative φ x =
      x (angPairA j)*fderiv ℝ φ x (EuclideanSpace.single (angPairB j) 1) -
      x (angPairB j)*fderiv ℝ φ x (EuclideanSpace.single (angPairA j) 1) := by
  fin_cases j <;> simp [testDerivative,coeff,Fin.sum_univ_three,angPairA,angPairB,EuclideanSpace.proj] <;> ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Weak derivative tested on the open chart. The adjoint is minus V minus its
divergence, including the factor 3 for dilation. -/
def WeakDerivativeOn (V : ConormalGenerator) (Ω : Set Phys) (u h : Phys → H) : Prop :=
  ∀ (φ : Phys → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x : Phys, (V.testDerivative φ x+V.div*φ x) • u x) = -∫ x : Phys, φ x • h x

/-- Cartesian H¹ supplies the first conormal derivative in distributions. -/
def ofGradient (V : ConormalGenerator) (g : Fin 3 → Phys → H) (x : Phys) : H :=
  ∑ j, (V.coeff j x) • g j x

private theorem coordinate_testVector (l : Phys →L[ℝ] ℝ) {u : Phys → H} {g : Fin 3 → Phys → H}
    (wu : HasHilbertWeakGradient u g) (φ : Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (j : Fin 3) :
    (∫ x : Phys, (l x*fderiv ℝ φ x (EuclideanSpace.single j 1)+l (EuclideanSpace.single j 1)*φ x) • u x) =
      -∫ x : Phys, φ x • (l x • g j x) := by
  let v := EuclideanSpace.single j (1:ℝ)
  have h := wu (fun x => φ x*l x) (hφ.mul l.contDiff) hc.mul_right v
  refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans (h.trans (congrArg Neg.neg
    (integral_congr_ae (ae_of_all _ fun x => ?_))))
  · rw [fderiv_fun_mul (hφ.differentiable (by simp) x) l.differentiableAt]
    simp [v,add_comm,mul_comm]
  · simp [v,ite_smul,smul_smul]

theorem weakDerivative_ofGradient (V : ConormalGenerator) (Ω : Set Phys) {u : Phys → H} {g : Fin 3 → Phys → H}
    (hu : MemLp u 2 (volume : Measure Phys)) (hg : ∀ j, MemLp (g j) 2 (volume : Measure Phys))
    (wu : HasHilbertWeakGradient u g) : V.WeakDerivativeOn Ω u (V.ofGradient g) := by
  intro φ hφ hc _
  let D (i : Fin 3) (x : Phys) := fderiv ℝ φ x (EuclideanSpace.single i 1)
  let a (i : Fin 3) (x : Phys) := V.coeff i x*D i x + V.coeff i (EuclideanSpace.single i 1)*φ x
  have hi (i : Fin 3) : Integrable (fun x : Phys => a i x • u x) := by
    apply (hu.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    · exact (((V.coeff i).continuous).mul ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)).add
        (continuous_const.mul hφ.continuous)
    · exact (hc.fderiv_apply ℝ _).mul_left.add hc.mul_left
  have hj (i : Fin 3) : Integrable (fun x : Phys => φ x • ((V.coeff i x) • g i x)) := by
    simp only [smul_smul]
    exact ((hg i).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      (hφ.continuous.mul (V.coeff i).continuous) hc.mul_right
  have he (x : Phys) : V.testDerivative φ x+V.div*φ x = ∑ i, a i x := by
    simp only [testDerivative,div,Finset.sum_mul,a,D,Finset.sum_add_distrib]
  simp only [he, Finset.sum_smul, ofGradient, Finset.smul_sum, integral_finsetSum _ (fun i _ => hi i),
    integral_finsetSum _ (fun i _ => hj i), ←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => coordinate_testVector (V.coeff i) wu φ hφ hc i

/-- All four vector fields vanish linearly at the tagged centre. -/
theorem ofGradient_sq_le (V : ConormalGenerator) (g : Fin 3 → Phys → H) (x : Phys) :
    ‖V.ofGradient g x‖^2 ≤ ‖x‖^2 * ∑ j, ‖g j x‖^2 := by
  by_cases hx : x = 0
  · subst x
    simp [ofGradient, map_zero]
  have hn := radial_rotation_energy_pointwise g hx
  have hmul (i : Fin 3) : ‖x‖*(x i/‖x‖) = x i := by field_simp
  cases V with
  | dilation =>
    have he : dilation.ofGradient g x = ‖x‖ • radialGradientField g x := by
      simp only [ofGradient,coeff,radialGradientField,Finset.smul_sum,smul_smul,hmul]
      rfl
    rw [he,norm_smul,Real.norm_eq_abs,abs_norm,mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [←hn]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  | rotation j =>
    have he : (rotation j).ofGradient g x = ‖x‖ • rotationGradientField g j x := by
      fin_cases j <;> simp [ofGradient,coeff,rotationGradientField,angPairA,angPairB,Fin.sum_univ_three,
        smul_smul,hmul,EuclideanSpace.proj,sub_eq_add_neg,add_comm]
    rw [he,norm_smul,Real.norm_eq_abs,abs_norm,mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (Finset.single_le_sum (f := fun i => ‖rotationGradientField g i x‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
      (by rw [←hn]; exact le_add_of_nonneg_left (sq_nonneg _))

end ConormalGenerator
end ThermalCrystals.Ground.ColumnRegularity
