import ThermalCrystals.PeriodicGreenSymbol

/-! Public copy of the file-private Fourier derivative lemma of
`PeriodicGreenSymbol`, without editing that module. -/

open MeasureTheory Filter Complex Topology
open scoped ENNReal ComplexConjugate ContDiff Laplacian

noncomputable section

namespace ThermalCrystals


/-- Fourier coefficient of a specified physical Cartesian derivative
(public copy of a file-private lemma of `PeriodicGreenSymbol`). -/
theorem periodicGreen_direction_coeff (Λ : Lattice) (j : Fin 3) (φ d : C(Cell, ℂ))
    (hφ : ContDiff ℝ ∞ (Λ.lift φ))
    (hd : ∀ x, Λ.lift d x = fderiv ℝ (Λ.lift φ) x (EuclideanSpace.single j 1))
    (n : Fin 3 → ℤ) :
    coeff d n = (Complex.I * (Λ.momentum 0 n j : ℂ)) * coeff φ n := by
  let χ := UnitAddTorus.mFourier (-n)
  let a : ℂ := Complex.I * (Λ.momentum 0 (-n) j : ℂ)
  have hχ : ContDiff ℝ ∞ (Λ.lift (⇑χ)) := Uniqueness.contDiff_lift_mFourier Λ (-n)
  let T : C(Cell, ℂ) := a • (χ * φ) + χ * d
  have h0 := mean_derivative_zero Λ (EuclideanSpace.single j 1) (χ * φ) T
    ((hχ.mul hφ).differentiable (by simp)) (by
      intro x
      change fderiv ℝ ((Λ.lift (⇑χ)) * (Λ.lift (⇑φ))) x _ = _
      rw [fderiv_mul (hχ.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [← hd x]
      have hchar := Uniqueness.fderiv_lift_mFourier Λ (-n) x j
      change fderiv ℝ (Λ.lift (⇑χ)) x (EuclideanSpace.single j 1) = a * Λ.lift (⇑χ) x at hchar
      rw [hchar]
      change _ = a * (Λ.lift χ x * Λ.lift φ x) + Λ.lift χ x * Λ.lift d x
      dsimp only [a, χ]
      ring)
  have hf : Integrable (fun x => a * (χ x * φ x)) μcell :=
    ((a • (χ * φ) : C(Cell, ℂ)).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hg : Integrable (fun x => χ x * d x) μcell :=
    (χ * d).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  change (∫ x, a * (χ x * φ x) + χ x * d x ∂μcell) = 0 at h0
  rw [integral_add hf hg, integral_const_mul] at h0
  change a * coeff φ n + coeff d n = 0 at h0
  have hp : Λ.momentum 0 (-n) = -Λ.momentum 0 n := by
    funext i
    simp [Lattice.momentum, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
  dsimp only [a] at h0
  rw [hp] at h0
  simp only [Pi.neg_apply, Complex.ofReal_neg] at h0
  linear_combination h0


end ThermalCrystals
