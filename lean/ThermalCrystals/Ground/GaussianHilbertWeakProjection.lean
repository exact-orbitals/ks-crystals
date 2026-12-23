module

public import ThermalCrystals.Ground.GaussianHilbertProjectionFloor
public import ThermalCrystals.Ground.GaussianScalarProjection
public import ThermalCrystals.Ground.ColumnHardy

/-!
# The projection floor for a weak gradient

The weak gradient is locally integrable with respect to Lebesgue measure.
-/

@[expose] public noncomputable section

open MeasureTheory RealAnalysis.WeakGradient
open scoped InnerProductSpace ContDiff ENNReal

namespace ThermalCrystals.Ground

local notation "μ" => degreeGaussianMeasure
local notation "vol" => (volume : Measure Phys)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem gaussianHilbertCoordinate_weakGradient (u : H) (im : Bool)
    {F : Phys → H} {D : Fin 3 → Phys → H}
    (hF : LocallyIntegrable F vol) (hD : ∀ k, LocallyIntegrable (D k) vol)
    (hw : HasHilbertWeakGradient F D) :
    HasWeakGradient (fun x => gaussianHilbertCoordinate u im (F x))
      (fun x => gaussianHilbertGradientCoordinate u im (fun k => D k x)) := by
  intro φ hφ hcs v
  let T := gaussianHilbertCoordinateCLM u im
  have hcont : Continuous (fun x => fderiv ℝ φ x v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hφ.continuous_fderiv (by simp))
  have h1 : Integrable (fun x => fderiv ℝ φ x v • F x) vol :=
    hF.integrable_smul_left_of_hasCompactSupport hcont (hcs.fderiv_apply ℝ v)
  have hs : LocallyIntegrable (fun x => ∑ k, v k • D k x) vol :=
    locallyIntegrable_finsetSum _ (fun k _ => (hD k).smul (v k))
  have h2 : Integrable (fun x => φ x • ∑ k, v k • D k x) vol :=
    hs.integrable_smul_left_of_hasCompactSupport hφ.continuous hcs
  let f1 : Phys → H := fun x => fderiv ℝ φ x v • F x
  let f2 : Phys → H := fun x => φ x • ∑ k, v k • D k x
  have hw' : (∫ x : Phys, f1 x ∂vol) = -(∫ x : Phys, f2 x ∂vol) := by
    simpa only [f1, f2] using hw φ hφ hcs v
  have h1' : (∫ x : Phys, T (f1 x) ∂vol) = T (∫ x : Phys, f1 x ∂vol) :=
    T.integral_comp_comm (show Integrable f1 vol from h1)
  have h2' : (∫ x : Phys, T (f2 x) ∂vol) = T (∫ x : Phys, f2 x ∂vol) :=
    T.integral_comp_comm (show Integrable f2 vol from h2)
  change (∫ x : Phys, gaussianHilbertCoordinate u im (F x) * fderiv ℝ φ x v ∂vol) =
    -(∫ x : Phys, ⟪gaussianHilbertGradientCoordinate u im (fun k => D k x), v⟫_ℝ *
      φ x ∂vol)
  calc
    _ = ∫ x : Phys, T (f1 x) ∂vol := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      simp only [f1, map_smul, smul_eq_mul, T, gaussianHilbertCoordinateCLM_apply, mul_comm]
    _ = -(∫ x : Phys, T (f2 x) ∂vol) :=
      h1'.trans ((congrArg T hw').trans ((map_neg T _).trans (congrArg Neg.neg h2'.symm)))
    _ = _ := by
      apply congrArg Neg.neg
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      simp only [f2, gaussianGradientCoordinate_eq_sum, map_smul, map_sum, smul_eq_mul, sum_inner,
        real_inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul,
        Finset.mul_sum, Finset.sum_mul, T, gaussianHilbertCoordinateCLM_apply]
      apply Finset.sum_congr rfl
      intro k _
      ring

/-- For a unit field with a weak gradient of Gaussian energy at most `(ℓ + p + 1) /
2`, the coefficients against the polynomials of degree at most `p` have squared sum at least `(p + 1
- ℓ) / (2 (p + 1))`. -/
theorem gaussianHilbert_projectionFloor [TopologicalSpace.SeparableSpace H]
    {p : ℕ} {F : Phys → H} {D : Fin 3 → Phys → H}
    (hFl : LocallyIntegrable F vol) (hDl : ∀ k, LocallyIntegrable (D k) vol)
    (hw : HasHilbertWeakGradient F D) (hF : MemLp F 2 μ)
    (hD : ∀ k, MemLp (D k) 2 μ) (hu : (∫ x, ‖F x‖ ^ 2 ∂μ) = 1)
    {ell : ℝ} (he : (∑ k, ∫ x, ‖D k x‖ ^ 2 ∂μ) ≤ (ell + (p : ℝ) + 1) / 2) :
    ((p : ℝ) + 1 - ell) / (2 * ((p : ℝ) + 1)) ≤
      ∑ i, ‖gaussianHilbertCoefficient (gaussianOrthonormalPolynomials p i : GaussianL2) F‖ ^ 2 := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  let : Countable w := hilbertBasis_countable b
  refine gaussianHilbert_projectionFloor_of_scalarGap b (gaussianOrthonormalPolynomials p)
    hF hD (fun j im => ?_) hu he
  have hreal : LocallyIntegrable (fun x : Phys => gaussianHilbertCoordinate (b j) im (F x)) vol :=
      by
    simpa only [gaussianHilbertCoordinateCLM_apply] using
      (gaussianLocallyIntegrable_comp_CLM (gaussianHilbertCoordinateCLM (b j) im) hFl)
  exact gaussianScalar_projectionGap (gaussianHilbertCoordinate_weakGradient (b j) im hFl hDl hw)
    hreal
    (gaussianGradientCoordinate_locallyIntegrable (b j) im hDl)
    (gaussianHilbertCoordinate_memLp (b j) im hF)
    (gaussianHilbertGradientCoordinate_memLp (b j) im hD) p

end ThermalCrystals.Ground
