module

public import ThermalCrystals.Ground.GaussianAnnularApproximation
public import ThermalCrystals.Defs

/-!
# Annular cutoffs and vector coefficients

An annular cutoff changes the coefficients `∫ g F dγ` of a Hilbert-valued field `F` little,
uniformly in `F` and in the Hilbert space.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff ENNReal

namespace ThermalCrystals.Ground

private theorem gaussianCoefficients_smul_integrable {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {u : Phys → ℝ} {F : Phys → H}
    (hu : MemLp u 2 degreeGaussianMeasure) (hF : MemLp F 2 degreeGaussianMeasure) :
    Integrable (fun x => u x • F x) degreeGaussianMeasure := by
  have h : MemLp (u • F) 1 degreeGaussianMeasure := hu.smul hF
  exact memLp_one_iff_integrable.1 h

private theorem gaussianCoefficient_smul_norm_le {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {u : Phys → ℝ} {F : Phys → H}
    (hu : MemLp u 2 degreeGaussianMeasure) (hF : MemLp F 2 degreeGaussianMeasure) :
    ‖∫ x, u x • F x ∂degreeGaussianMeasure‖ ≤
      Real.sqrt (∫ x, u x ^ 2 ∂degreeGaussianMeasure) *
        Real.sqrt (∫ x, ‖F x‖ ^ 2 ∂degreeGaussianMeasure) := by
  have hU : MemLp (fun x => ‖u x‖) (ENNReal.ofReal 2) degreeGaussianMeasure := by
    simpa only [ENNReal.ofReal_ofNat] using hu.norm
  have hN : MemLp (fun x => ‖F x‖) (ENNReal.ofReal 2) degreeGaussianMeasure := by
    simpa only [ENNReal.ofReal_ofNat] using hF.norm
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun x => norm_nonneg (u x)) (ae_of_all _ fun x => norm_nonneg (F x)) hU hN
  calc
    _ ≤ ∫ x, ‖u x • F x‖ ∂degreeGaussianMeasure := norm_integral_le_integral_norm _
    _ = ∫ x, ‖u x‖ * ‖F x‖ ∂degreeGaussianMeasure :=
      integral_congr_ae (ae_of_all _ fun x => norm_smul (u x) (F x))
    _ ≤ _ := by simpa only [Real.sqrt_eq_rpow, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hh

private theorem gaussianCoefficient_memLp_mul_bounded
    {p k : Phys → ℝ} (hp : MemLp p 2 degreeGaussianMeasure)
    (hk : Continuous k) (hbound : ∀ x, |k x| ≤ 1) :
    MemLp (fun x => k x * p x) 2 degreeGaussianMeasure := by
  refine hp.norm.mono' (hk.aestronglyMeasurable.mul hp.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  simpa only [norm_mul, Real.norm_eq_abs, one_mul] using
    mul_le_mul_of_nonneg_right (hbound x) (abs_nonneg (p x))

/-- One annular cutoff changes the coefficient of every member of a finite family by at most `ε`,
for every target space and every field with squared Gaussian norm at most one. -/
theorem gaussianFiniteFamily_annular_coeffApprox {ι : Type*}
    (I : Finset ι) (g : ι → Phys → ℝ)
    (hg : ∀ i ∈ I, MemLp (g i) 2 degreeGaussianMeasure) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℝ, ∃ ψ : ℝ → ℝ, 0 < a ∧ a < b ∧ ContDiff ℝ ∞ ψ ∧
      tsupport ψ ⊆ Set.Icc a b ∧ (∀ t, 0 ≤ ψ t ∧ ψ t ≤ 1) ∧
      ∀ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
        {F : Phys → H},
        MemLp F 2 degreeGaussianMeasure → (∫ x, ‖F x‖ ^ 2 ∂degreeGaussianMeasure) ≤ 1 →
        ∀ i ∈ I, ‖(∫ x, g i x • F x ∂degreeGaussianMeasure) -
          (∫ x, (ψ ‖x‖ * g i x) • F x ∂degreeGaussianMeasure)‖ < ε := by
  obtain ⟨a,b,ψ,ha,hab,hs,hc,hψ,hError⟩ :=
    gaussianFiniteFamily_annular_approx I g hg (sq_pos_of_pos hε)
  refine ⟨a,b,ψ,ha,hab,hs,hc,hψ,?_⟩
  intro H _ _ _ F hF hmass i hi
  let χ (x : Phys) := ψ ‖x‖
  let p := g i
  let w (x : Phys) := (1 - χ x) * p x
  have hχ : Continuous χ := hs.continuous.comp continuous_norm
  have hp := hg i hi
  have hpχ : MemLp (fun x => χ x * p x) 2 degreeGaussianMeasure :=
    gaussianCoefficient_memLp_mul_bounded hp hχ (fun x => by
      rw [abs_of_nonneg (hψ ‖x‖).1]
      exact (hψ ‖x‖).2)
  have hw : MemLp w 2 degreeGaussianMeasure :=
    gaussianCoefficient_memLp_mul_bounded hp (continuous_const.sub hχ) (fun x => by
      rw [abs_of_nonneg (sub_nonneg.mpr (hψ ‖x‖).2)]
      exact sub_le_self _ (hψ ‖x‖).1)
  have herr : (∫ x, w x ^ 2 ∂degreeGaussianMeasure) < ε ^ 2 := hError i hi
  have hmRoot : Real.sqrt (∫ x, ‖F x‖ ^ 2 ∂degreeGaussianMeasure) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hmass
  have hEroot : Real.sqrt (∫ x, w x ^ 2 ∂degreeGaussianMeasure) < ε := by
    rw [← Real.sqrt_sq hε.le]
    exact Real.sqrt_lt_sqrt (integral_nonneg (fun x => sq_nonneg (w x))) herr
  change ‖(∫ x, p x • F x ∂degreeGaussianMeasure) -
    (∫ x, (χ x * p x) • F x ∂degreeGaussianMeasure)‖ < ε
  rw [← integral_sub (gaussianCoefficients_smul_integrable hp hF)
    (gaussianCoefficients_smul_integrable hpχ hF)]
  have hI : (∫ x, p x • F x - (χ x * p x) • F x ∂degreeGaussianMeasure) =
      ∫ x, w x • F x ∂degreeGaussianMeasure := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change p x • F x - (χ x * p x) • F x = w x • F x
    rw [← sub_smul]
    change (p x - χ x * p x) • F x = ((1 - χ x) * p x) • F x
    rw [sub_mul, one_mul]
  rw [hI]
  calc
    _ ≤ Real.sqrt (∫ x, w x ^ 2 ∂degreeGaussianMeasure) *
        Real.sqrt (∫ x, ‖F x‖ ^ 2 ∂degreeGaussianMeasure) :=
      gaussianCoefficient_smul_norm_le hw hF
    _ ≤ Real.sqrt (∫ x, w x ^ 2 ∂degreeGaussianMeasure) := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hmRoot (Real.sqrt_nonneg _)
    _ < ε := hEroot

end ThermalCrystals.Ground
