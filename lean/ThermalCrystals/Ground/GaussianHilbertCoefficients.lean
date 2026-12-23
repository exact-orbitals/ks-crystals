module

public import ThermalCrystals.Ground.GaussianHilbertCoordinateEnergy
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import ThermalCrystals.Defs

/-!
# Coefficients of a Hilbert-valued field

The coefficient `∫ a F dγ` of a Hilbert-valued field gives, coordinate by coordinate, the
coefficients of the scalar degree projections.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace ThermalCrystals.Ground

local notation "μ" => degreeGaussianMeasure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]

/-- The real or imaginary Hilbert coordinate as a continuous real-linear functional. -/
def gaussianHilbertCoordinateCLM (u : H) (im : Bool) : H →L[ℝ] ℝ :=
  (if im then Complex.imCLM else Complex.reCLM).comp ((innerSL ℂ u).restrictScalars ℝ)

theorem gaussianHilbertCoordinateCLM_apply (u : H) (im : Bool) (z : H) :
    gaussianHilbertCoordinateCLM u im z = gaussianHilbertCoordinate u im z := by
  cases im <;> rfl

/-- The coefficient `∫ a F dγ` of a field `F` against a real function `a`. -/
def gaussianHilbertCoefficient (a : GaussianL2) (F : Phys → H) : H :=
  ∫ x, a x • F x ∂μ

theorem gaussianHilbertCoordinate_coefficient [CompleteSpace H]
    (a : GaussianL2) (u : H) (im : Bool) {F : Phys → H} (hF : MemLp F 2 μ) :
    gaussianHilbertCoordinate u im (gaussianHilbertCoefficient a F) =
      ∫ x, a x * gaussianHilbertCoordinate u im (F x) ∂μ := by
  have h : Integrable (fun x => a x • F x) μ :=
    memLp_one_iff_integrable.1 ((Lp.memLp a).smul hF)
  let C := gaussianHilbertCoordinateCLM u im
  change gaussianHilbertCoordinate u im (∫ x, a x • F x ∂μ) = _
  rw [← gaussianHilbertCoordinateCLM_apply, ← C.integral_comp_comm h]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change C (a x • F x) = a x * gaussianHilbertCoordinate u im (F x)
  rw [map_smul, gaussianHilbertCoordinateCLM_apply, smul_eq_mul]

/-- The squared norm of the degree projection of one real coordinate is the sum of the squares of
that coordinate of the vector coefficients. -/
theorem gaussianHilbertCoordinate_projectionSq [CompleteSpace H] {ι : Type*} [Fintype ι]
    {p : ℕ} (e : OrthonormalBasis ι ℝ (gaussianDegreeSpace p))
    (u : H) (im : Bool) {F : Phys → H} (hF : MemLp F 2 μ) :
    ‖(gaussianDegreeSpace p).starProjection
      ((gaussianHilbertCoordinate_memLp u im hF).toLp
        (fun x => gaussianHilbertCoordinate u im (F x)))‖ ^ 2 =
      ∑ i, (gaussianHilbertCoordinate u im (gaussianHilbertCoefficient (e i : GaussianL2) F)) ^ 2 := by
  rw [gaussianDegreeProjection_sq_eq_sum e]
  apply Finset.sum_congr rfl
  intro i _
  rw [gaussianHilbertCoordinate_coefficient _ _ _ hF]
  congr 1
  apply integral_congr_ae
  refine (gaussianHilbertCoordinate_memLp u im hF).coeFn_toLp.mono fun x hx => ?_
  change (e i : GaussianL2) x * _ = (e i : GaussianL2) x * _
  rw [hx]

/-- The squared norms of the vector coefficients sum to the squared norms of the degree projections
of all real coordinates. -/
theorem gaussianHilbertProjection_mass [CompleteSpace H] {ι κ : Type*}
    [Countable ι] [Fintype κ] (b : HilbertBasis ι ℂ H)
    {p : ℕ} (e : OrthonormalBasis κ ℝ (gaussianDegreeSpace p))
    {F : Phys → H} (hF : MemLp F 2 μ) :
    ENNReal.ofReal (∑ i, ‖gaussianHilbertCoefficient (e i : GaussianL2) F‖ ^ 2) =
      ∑' j, (ENNReal.ofReal
        (‖(gaussianDegreeSpace p).starProjection
          ((gaussianHilbertCoordinate_memLp (b j) false hF).toLp
            (fun x => gaussianHilbertCoordinate (b j) false (F x)))‖ ^ 2) +
      ENNReal.ofReal
        (‖(gaussianDegreeSpace p).starProjection
          ((gaussianHilbertCoordinate_memLp (b j) true hF).toLp
            (fun x => gaussianHilbertCoordinate (b j) true (F x)))‖ ^ 2)) := by
  let C (i : κ) := gaussianHilbertCoefficient (e i : GaussianL2) F
  let R (j : ι) (i : κ) := ENNReal.ofReal (gaussianHilbertCoordinate (b j) false (C i) ^ 2)
  let I (j : ι) (i : κ) := ENNReal.ofReal (gaussianHilbertCoordinate (b j) true (C i) ^ 2)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg ‖C i‖)]
  calc
    _ = ∑ i, ∑' j, (R j i + I j i) := by
      exact Finset.sum_congr rfl fun i _ => hilbertParseval_real_imag b (C i)
    _ = ∑' j, ∑ i, (R j i + I j i) := by
      simpa only [tsum_fintype] using
        (tsum_comm : (∑' i, ∑' j, (R j i + I j i)) = ∑' j, ∑' i, (R j i + I j i))
    _ = _ := by
      apply tsum_congr
      intro j
      rw [gaussianHilbertCoordinate_projectionSq e (b j) false hF,
        gaussianHilbertCoordinate_projectionSq e (b j) true hF, Finset.sum_add_distrib,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]

theorem gaussianLocallyIntegrable_comp_CLM {K L : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup L] [NormedSpace ℝ L]
    (T : K →L[ℝ] L) {f : Phys → K} (hf : LocallyIntegrable f (volume : Measure Phys)) :
    LocallyIntegrable (fun x => T (f x)) (volume : Measure Phys) := by
  intro x
  obtain ⟨s, hs, h⟩ := hf x
  exact ⟨s, hs, T.integrable_comp h⟩

omit [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] in
theorem gaussianGradientCoordinate_eq_sum (u : H) (im : Bool) (g : Fin 3 → H) :
    gaussianHilbertGradientCoordinate u im g =
      ∑ k, gaussianHilbertCoordinate u im (g k) • EuclideanSpace.single k 1 := by
  ext i
  simp [gaussianHilbertGradientCoordinate, EuclideanSpace.single, Pi.single_apply]

/-- The real coordinate of a locally integrable Hilbert-valued gradient is locally integrable. -/
theorem gaussianGradientCoordinate_locallyIntegrable (u : H) (im : Bool)
    {D : Fin 3 → Phys → H} (hD : ∀ k, LocallyIntegrable (D k) (volume : Measure Phys)) :
    LocallyIntegrable (fun x => gaussianHilbertGradientCoordinate u im (fun k => D k x))
      (volume : Measure Phys) := by
  simp_rw [gaussianGradientCoordinate_eq_sum, ← gaussianHilbertCoordinateCLM_apply]
  refine locallyIntegrable_finsetSum _ (fun k _ => ?_)
  exact gaussianLocallyIntegrable_comp_CLM
    ((ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single k (1 : ℝ))).comp
      (gaussianHilbertCoordinateCLM u im)) (hD k)

end ThermalCrystals.Ground
