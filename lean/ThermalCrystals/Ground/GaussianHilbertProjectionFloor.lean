module

public import ThermalCrystals.Ground.GaussianHilbertCoefficients
public import ThermalCrystals.Defs

/-!
# The projection floor from scalar degree gaps

The scalar degree gap is summed over the real coordinates of a Hilbert-valued field.
-/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace ThermalCrystals.Ground

local notation "μ" => degreeGaussianMeasure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
variable {ι κ : Type*} [Countable ι] [Fintype κ]

/-- One real coordinate of the field in Gaussian `L²`. -/
abbrev gaussianHilbertScalarLp (u : H) (im : Bool) {F : Phys → H} (hF : MemLp F 2 μ) :=
  (gaussianHilbertCoordinate_memLp u im hF).toLp
    (fun x => gaussianHilbertCoordinate u im (F x))

/-- The gradient of one real coordinate in Gaussian `L²`. -/
abbrev gaussianHilbertScalarGradientLp (u : H) (im : Bool)
    {D : Fin 3 → Phys → H} (hD : ∀ k, MemLp (D k) 2 μ) :=
  (gaussianHilbertGradientCoordinate_memLp u im hD).toLp
    (fun x => gaussianHilbertGradientCoordinate u im (fun k => D k x))

/-- If every real coordinate satisfies the degree gap and a unit field has Dirichlet energy at most
`(ℓ + p + 1) / 2`, the coefficients of degree at most `p` have squared sum at least `(p + 1 - ℓ) /
(2 (p + 1))`. -/
theorem gaussianHilbert_projectionFloor_of_scalarGap (b : HilbertBasis ι ℂ H)
    {p : ℕ} (e : OrthonormalBasis κ ℝ (gaussianDegreeSpace p))
    {F : Phys → H} {D : Fin 3 → Phys → H}
    (hF : MemLp F 2 μ) (hD : ∀ k, MemLp (D k) 2 μ)
    (hgap : ∀ (j : ι) (im : Bool),
      ((p : ℝ) + 1) * ‖gaussianHilbertScalarLp (b j) im hF -
          (gaussianDegreeSpace p).starProjection (gaussianHilbertScalarLp (b j) im hF)‖ ^ 2
        ≤ ‖gaussianHilbertScalarGradientLp (b j) im hD‖ ^ 2)
    (hunit : (∫ x, ‖F x‖ ^ 2 ∂μ) = 1) {ell : ℝ}
    (henergy : (∑ k, ∫ x, ‖D k x‖ ^ 2 ∂μ) ≤ (ell + (p : ℝ) + 1) / 2) :
    ((p : ℝ) + 1 - ell) / (2 * ((p : ℝ) + 1)) ≤
      ∑ i, ‖gaussianHilbertCoefficient (e i : GaussianL2) F‖ ^ 2 := by
  let c : ℝ := p + 1
  let c' := ENNReal.ofReal c
  let A (j : ι) (im : Bool) := ENNReal.ofReal (‖gaussianHilbertScalarLp (b j) im hF‖ ^ 2)
  let B (j : ι) (im : Bool) := ENNReal.ofReal
    (‖(gaussianDegreeSpace p).starProjection (gaussianHilbertScalarLp (b j) im hF)‖ ^ 2)
  let C (j : ι) (im : Bool) := ENNReal.ofReal
    (‖gaussianHilbertScalarGradientLp (b j) im hD‖ ^ 2)
  have hc : 0 < c := by dsimp [c]; positivity
  have hpoint (j : ι) (im : Bool) : c' * A j im ≤ c' * B j im + C j im := by
    let f := gaussianHilbertScalarLp (b j) im hF
    let U := gaussianDegreeSpace p
    let d := gaussianHilbertScalarGradientLp (b j) im hD
    have hp := U.norm_sq_eq_add_norm_sq_starProjection f
    rw [Submodule.starProjection_orthogonal_val] at hp
    have hg : c * ‖f - U.starProjection f‖ ^ 2 ≤ ‖d‖ ^ 2 := hgap j im
    have hh : c * ‖f‖ ^ 2 ≤ c * ‖U.starProjection f‖ ^ 2 + ‖d‖ ^ 2 := by
      rw [hp, mul_add]
      exact add_le_add (le_refl _) hg
    change ENNReal.ofReal c * ENNReal.ofReal (‖f‖ ^ 2) ≤
      ENNReal.ofReal c * ENNReal.ofReal (‖U.starProjection f‖ ^ 2) + ENNReal.ofReal (‖d‖ ^ 2)
    rw [← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul hc.le,
      ← ENNReal.ofReal_add (mul_nonneg hc.le (sq_nonneg _)) (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hh
  have hSum : c' * (∑' j, (A j false + A j true)) ≤
      c' * (∑' j, (B j false + B j true)) + ∑' j, (C j false + C j true) := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
    apply tsum_le_tsum
    intro j
    simp only [mul_add]
    exact (add_le_add (hpoint j false) (hpoint j true)).trans_eq (by ac_rfl)
  rw [← gaussianHilbertCoordinate_mass b hF, ← gaussianHilbertProjection_mass b e hF,
    ← gaussianHilbertCoordinate_energy b hD] at hSum
  have hI {u : Phys → H} (hu : MemLp u 2 μ) :
      (∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) ∂μ) = ENNReal.ofReal (∫ x, ‖u x‖ ^ 2 ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu)
      (ae_of_all _ fun x => sq_nonneg ‖u x‖)).symm
  have hEint : (∑ k, ∫⁻ x, ENNReal.ofReal (‖D k x‖ ^ 2) ∂μ) =
      ENNReal.ofReal (∑ k, ∫ x, ‖D k x‖ ^ 2 ∂μ) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => integral_nonneg (fun x => sq_nonneg ‖D k x‖))]
    exact Finset.sum_congr rfl fun k _ => hI (hD k)
  rw [hI hF, hunit, ENNReal.ofReal_one, mul_one, hEint] at hSum
  let S : ℝ := ∑ i, ‖gaussianHilbertCoefficient (e i : GaussianL2) F‖ ^ 2
  let Q : ℝ := ∑ k, ∫ x, ‖D k x‖ ^ 2 ∂μ
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  change ENNReal.ofReal c ≤ ENNReal.ofReal c * ENNReal.ofReal S + ENNReal.ofReal Q at hSum
  rw [← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_add (mul_nonneg hc.le hS) hQ] at hSum
  have hMassEnergy : c ≤ c * S + Q :=
      (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hc.le hS) hQ)).1 hSum
  change (c - ell) / (2 * c) ≤ S
  apply (div_le_iff₀ (by positivity : 0 < 2 * c)).2
  have hh : Q ≤ (ell + c) / 2 := by simpa only [c, add_assoc] using henergy
  linarith only [hMassEnergy, hh, show S * (2 * c) = 2 * (c * S) by ring]

end ThermalCrystals.Ground
