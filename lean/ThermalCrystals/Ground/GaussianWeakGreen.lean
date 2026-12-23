module

public import ThermalCrystals.Ground.GaussianCompactGreen
public import ThermalCrystals.Ground.GaussianCutoffLimit
public import ThermalCrystals.Ground.GaussianPolynomialMoments
public import ThermalCrystals.Ground.GaussianPolynomialDegree

/-!
# The Gaussian Green identity for a weak gradient
-/

@[expose] public noncomputable section

open MeasureTheory MvPolynomial RealAnalysis.WeakGradient
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground

private theorem degreeGaussianMeasure_eq :
    degreeGaussianMeasure = (volume : Measure Phys).withDensity
      (fun x => ENNReal.ofReal (gaussianUnitWeight x)) := by
  unfold degreeGaussianMeasure
  congr 1
  funext x
  unfold gaussianUnitWeight
  congr 2
  ring

private theorem gaussianUnitWeight_measurable :
    Measurable (fun x : Phys => ENNReal.ofReal (gaussianUnitWeight x)) := by
  unfold gaussianUnitWeight
  fun_prop

private theorem gaussianUnitWeight_ofReal_toReal (x : Phys) :
    (ENNReal.ofReal (gaussianUnitWeight x)).toReal = gaussianUnitWeight x :=
  ENNReal.toReal_ofReal (Real.exp_pos _).le

private theorem integrable_mul_gaussianUnitWeight {w : Phys → ℝ}
    (h : Integrable w degreeGaussianMeasure) :
    Integrable (fun x => gaussianUnitWeight x * w x) := by
  rw [degreeGaussianMeasure_eq] at h
  simpa only [gaussianUnitWeight_ofReal_toReal, smul_eq_mul] using
    (integrable_withDensity_iff_integrable_smul' gaussianUnitWeight_measurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).1 h

private theorem integral_degreeGaussianMeasure (w : Phys → ℝ) :
    (∫ x, w x ∂degreeGaussianMeasure) = ∫ x, gaussianUnitWeight x * w x := by
  rw [degreeGaussianMeasure_eq,
    integral_withDensity_eq_integral_toReal_smul gaussianUnitWeight_measurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [gaussianUnitWeight_ofReal_toReal, smul_eq_mul]

/-- The one-direction contribution to the Gaussian adjoint of differentiation. -/
private def gaussianDirectionalGenerator (p : Poly3) (i : Fin 3) (x : Phys) : ℝ :=
  x i * peval p x - peval (pderiv i p) x

private theorem gaussianDirectionalGenerator_memLp (p : Poly3) (i : Fin 3) :
    MemLp (gaussianDirectionalGenerator p i) 2 degreeGaussianMeasure := by
  have heval : peval (X i * p - pderiv i p) = gaussianDirectionalGenerator p i := by
    funext x
    simp only [gaussianDirectionalGenerator, peval_sub, peval_mul, peval_X]
  rw [← heval]
  exact gaussianPolynomial_memLp (X i * p - pderiv i p)

private theorem gaussianCutoff_left_factor (χ w u t δ p : ℝ) :
    χ * (w * (u * t)) - δ * (w * (u * p)) =
      u * (w * χ * t - w * δ * p) := by ring

private theorem gaussianCutoff_right_factor (χ w u p : ℝ) :
    u * (w * χ * p) = χ * (w * (u * p)) := by ring

private theorem gaussianWeakGreen_removeDirection
    {f : Phys → ℝ} {df : Phys → Phys} (hweak : HasWeakGradient f df)
    (hfloc : LocallyIntegrable f (volume : Measure Phys))
    (hdloc : LocallyIntegrable df (volume : Measure Phys))
    (p : Poly3) (i : Fin 3)
    (ha : Integrable (fun x => gaussianUnitWeight x * (f x * gaussianDirectionalGenerator p i x)))
    (hb : Integrable (fun x => gaussianUnitWeight x * (df x i * peval p x)))
    (hc : Integrable (fun x => gaussianUnitWeight x * (f x * peval p x))) :
    (∫ x, gaussianUnitWeight x * (f x * gaussianDirectionalGenerator p i x)) =
      ∫ x, gaussianUnitWeight x * (df x i * peval p x) := by
  let e : Phys := EuclideanSpace.single i 1
  let A (x : Phys) := gaussianUnitWeight x * (f x * gaussianDirectionalGenerator p i x)
  let B (x : Phys) := gaussianUnitWeight x * (df x i * peval p x)
  let C (x : Phys) := gaussianUnitWeight x * (f x * peval p x)
  change (∫ x, A x) = ∫ x, B x
  apply gaussianGreenCutoff_remove (μ := (volume : Measure Phys))
    (a := A) (b := B) (c := C) ha hb hc e
  intro n
  let χ : Phys → ℝ := gaussianGreenCutoff n
  let D (x : Phys) := fderiv ℝ χ x e
  let L (x : Phys) := f x * (gaussianUnitWeight x * χ x * gaussianDirectionalGenerator p i x -
    gaussianUnitWeight x * D x * peval p x)
  let R (x : Phys) := df x i * (gaussianUnitWeight x * χ x * peval p x)
  change (∫ x, χ x * A x - D x * C x) = ∫ x, χ x * B x
  have htest : (∫ x, L x) = ∫ x, R x :=
    (gaussianCompactGreen_direction hweak hfloc hdloc
      (gaussianGreenCutoff_smooth n) (gaussianGreenCutoff_support n) p i).2.2
  calc
    _ = ∫ x, L x := integral_congr_ae (ae_of_all _ fun x =>
      gaussianCutoff_left_factor (χ x) (gaussianUnitWeight x) (f x)
        (gaussianDirectionalGenerator p i x) (D x) (peval p x))
    _ = ∫ x, R x := htest
    _ = _ := integral_congr_ae (ae_of_all _ fun x =>
      gaussianCutoff_right_factor (χ x) (gaussianUnitWeight x) (df x i) (peval p x))

/-- The product of two `L²` functions is integrable. -/
private theorem gaussianIntegrable_two_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => u x * v x) μ := by
  let : ENNReal.HolderTriple 2 2 1 := ENNReal.HolderConjugate.instTwoTwo
  change Integrable (u * v) μ
  exact MemLp.integrable_mul (p := 2) (q := 2) hu hv

/-- The field paired pointwise with the directional Gaussian generator. -/
private def directionLeft (f : Phys → ℝ) (p : Poly3) (i : Fin 3) (x : Phys) :=
  f x * gaussianDirectionalGenerator p i x

/-- The weak derivative paired pointwise with its polynomial test. -/
private def directionRight (df : Phys → Phys) (p : Poly3) (i : Fin 3) (x : Phys) :=
  df x i * peval p x

/-- The field and polynomial product in the derivative-of-cutoff error. -/
private def directionError (f : Phys → ℝ) (p : Poly3) (x : Phys) :=
  f x * peval p x

private theorem directionLeft_integrable {f : Phys → ℝ} (hf : MemLp f 2 degreeGaussianMeasure)
    (p : Poly3) (i : Fin 3) : Integrable (directionLeft f p i) degreeGaussianMeasure :=
  gaussianIntegrable_two_mul hf (gaussianDirectionalGenerator_memLp p i)

private theorem directionRight_integrable {df : Phys → Phys} (hd : MemLp df 2 degreeGaussianMeasure)
    (p : Poly3) (i : Fin 3) : Integrable (directionRight df p i) degreeGaussianMeasure := by
  let e : Phys := EuclideanSpace.single i 1
  have hinner : MemLp (fun x : Phys => ⟪df x, e⟫_ℝ) 2 degreeGaussianMeasure :=
    hd.inner_const (𝕜 := ℝ) e
  have hcoord_eq : (fun x : Phys => ⟪df x, e⟫_ℝ) = fun x => df x i := by
    funext x
    simp [e, EuclideanSpace.inner_single_right]
  rw [hcoord_eq] at hinner
  have hp : MemLp (peval p) 2 degreeGaussianMeasure := gaussianPolynomial_memLp p
  exact gaussianIntegrable_two_mul hinner hp

private theorem directionError_integrable {f : Phys → ℝ} (hf : MemLp f 2 degreeGaussianMeasure)
    (p : Poly3) : Integrable (directionError f p) degreeGaussianMeasure :=
  gaussianIntegrable_two_mul hf (gaussianPolynomial_memLp p)

private theorem gaussianWeakGreen_direction
    {f : Phys → ℝ} {df : Phys → Phys} (hweak : HasWeakGradient f df)
    (hfloc : LocallyIntegrable f (volume : Measure Phys))
    (hdloc : LocallyIntegrable df (volume : Measure Phys))
    (hf : MemLp f 2 degreeGaussianMeasure) (hd : MemLp df 2 degreeGaussianMeasure)
    (p : Poly3) (i : Fin 3) :
    (∫ x, directionLeft f p i x ∂degreeGaussianMeasure) =
      ∫ x, directionRight df p i x ∂degreeGaussianMeasure := by
  have ha := integrable_mul_gaussianUnitWeight (w := directionLeft f p i)
    (directionLeft_integrable hf p i)
  have hb := integrable_mul_gaussianUnitWeight (w := directionRight df p i)
    (directionRight_integrable hd p i)
  have hc := integrable_mul_gaussianUnitWeight (w := directionError f p)
    (directionError_integrable hf p)
  calc
    _ = ∫ x, gaussianUnitWeight x * directionLeft f p i x :=
      integral_degreeGaussianMeasure (directionLeft f p i)
    _ = ∫ x, gaussianUnitWeight x * directionRight df p i x :=
      gaussianWeakGreen_removeDirection hweak hfloc hdloc p i ha hb hc
    _ = _ := (integral_degreeGaussianMeasure (directionRight df p i)).symm

/-- For a function and weak gradient in Gaussian `L²`, the pairing of the gradient with `∇q` is the
pairing of the function with `(-Δ + x ⋅ ∇) q`. -/
theorem gaussianWeakGreen
    {f : Phys → ℝ} {df : Phys → Phys} (hweak : HasWeakGradient f df)
    (hfloc : LocallyIntegrable f (volume : Measure Phys))
    (hdloc : LocallyIntegrable df (volume : Measure Phys))
    (hf : MemLp f 2 degreeGaussianMeasure) (hd : MemLp df 2 degreeGaussianMeasure) (q : Poly3) :
    let a : Phys → ℝ := fun x => f x * peval (gaussianPolynomialGenerator q) x
    let b : Phys → ℝ := fun x => ∑ i : Fin 3, df x i * peval (pderiv i q) x
    Integrable a degreeGaussianMeasure ∧ Integrable b degreeGaussianMeasure ∧
      (∫ x, a x ∂degreeGaussianMeasure) = ∫ x, b x ∂degreeGaussianMeasure := by
  let A (i : Fin 3) := directionLeft f (pderiv i q) i
  let B (i : Fin 3) := directionRight df (pderiv i q) i
  have hA (i : Fin 3) : Integrable (A i) degreeGaussianMeasure :=
    directionLeft_integrable hf (pderiv i q) i
  have hB (i : Fin 3) : Integrable (B i) degreeGaussianMeasure :=
    directionRight_integrable hd (pderiv i q) i
  have hAB (i : Fin 3) :
      (∫ x, A i x ∂degreeGaussianMeasure) = ∫ x, B i x ∂degreeGaussianMeasure :=
    gaussianWeakGreen_direction hweak hfloc hdloc hf hd (pderiv i q) i
  have hsum (x : Phys) :
      f x * peval (gaussianPolynomialGenerator q) x = ∑ i : Fin 3, A i x := by
    rw [gaussianPolynomialGenerator_apply]
    simp only [peval_sub, peval_sum, peval_mul, peval_X, A, directionLeft,
      gaussianDirectionalGenerator,
      ← Finset.mul_sum, Finset.sum_sub_distrib]
  change Integrable (fun x => f x * peval (gaussianPolynomialGenerator q) x)
      degreeGaussianMeasure ∧ Integrable (fun x => ∑ i : Fin 3, B i x) degreeGaussianMeasure ∧ _
  refine ⟨gaussianIntegrable_two_mul hf (gaussianPolynomial_memLp (gaussianPolynomialGenerator q)),
    integrable_finsetSum _ (fun i _ => hB i), ?_⟩
  change (∫ x, f x * peval (gaussianPolynomialGenerator q) x ∂degreeGaussianMeasure) =
    ∫ x, (∑ i : Fin 3, B i x) ∂degreeGaussianMeasure
  calc
    _ = ∫ x, (∑ i : Fin 3, A i x) ∂degreeGaussianMeasure :=
      integral_congr_ae (ae_of_all _ hsum)
    _ = ∑ i : Fin 3, ∫ x, A i x ∂degreeGaussianMeasure :=
      integral_finsetSum Finset.univ (fun i _ => hA i)
    _ = ∑ i : Fin 3, ∫ x, B i x ∂degreeGaussianMeasure :=
      Finset.sum_congr rfl (fun i _ => hAB i)
    _ = _ := (integral_finsetSum Finset.univ (fun i _ => hB i)).symm

end ThermalCrystals.Ground
