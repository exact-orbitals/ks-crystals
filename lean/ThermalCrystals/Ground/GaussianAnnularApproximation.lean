module

public import ThermalCrystals.Ground.GaussianPolynomialMoments
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import ThermalCrystals.Defs

/-!
# One annulus for finitely many functions
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace ThermalCrystals.Ground

/-- The outer length scale of the annular cutoff. -/
private def annularScale (n : ℕ) : ℝ := (n : ℝ) + 1

private theorem annularScale_pos (n : ℕ) : 0 < annularScale n := by
  unfold annularScale
  positivity

/-- The midpoint of the radial interval where the cutoff is one. -/
private def annularCentre (n : ℕ) : ℝ :=
  (annularScale n + (annularScale n)⁻¹) / 2

/-- A smooth bump on the radial half-line. -/
private def annularBump (n : ℕ) : ContDiffBump (annularCentre n) where
  rIn := annularScale n / 2
  rOut := annularScale n / 2 + (annularScale n)⁻¹ / 4
  rIn_pos := div_pos (annularScale_pos n) (by norm_num)
  rIn_lt_rOut := lt_add_of_pos_right _ (div_pos (inv_pos.mpr (annularScale_pos n)) (by norm_num))

/-- The lower endpoint of the radial support. -/
private def annularLower (n : ℕ) : ℝ := (annularScale n)⁻¹ / 4

/-- The upper endpoint of the radial support. -/
private def annularUpper (n : ℕ) : ℝ :=
  annularScale n + 3 * (annularScale n)⁻¹ / 4

private theorem annularBump_support (n : ℕ) :
    tsupport (annularBump n : ℝ → ℝ) ⊆ Icc (annularLower n) (annularUpper n) := by
  intro t ht
  rw [(annularBump n).tsupport_eq, Metric.mem_closedBall, Real.dist_eq] at ht
  have hh := abs_le.mp ht
  have hlo := hh.1
  have hhi := hh.2
  dsimp only [annularBump, annularCentre] at hlo hhi
  exact ⟨by unfold annularLower; linarith, by unfold annularUpper; linarith⟩

private theorem annularBump_eventually_one {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n in atTop, (annularBump n : ℝ → ℝ) t = 1 := by
  have hR : Tendsto annularScale atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hInv : Tendsto (fun n => (annularScale n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hR
  filter_upwards [hR.eventually_ge_atTop t, hInv.eventually (Iio_mem_nhds ht)] with n htn hin
  apply (annularBump n).one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  change -(annularScale n / 2) ≤ t - annularCentre n ∧
    t - annularCentre n ≤ annularScale n / 2
  have hp := (inv_pos.mpr (annularScale_pos n)).le
  unfold annularCentre
  exact ⟨by linarith [le_of_lt hin], by linarith⟩

private theorem annularGaussian_tendsto (g : Phys → ℝ) (hg : MemLp g 2 degreeGaussianMeasure) :
    Tendsto (fun n => ∫ x, ((1 - (annularBump n : ℝ → ℝ) ‖x‖) * g x) ^ 2
        ∂degreeGaussianMeasure) atTop (𝓝 0) := by
  let Q (n : ℕ) (x : Phys) := ((1 - (annularBump n : ℝ → ℝ) ‖x‖) * g x) ^ 2
  have hne : ∀ᵐ x : Phys ∂degreeGaussianMeasure, x ≠ 0 := by
    rw [ae_iff, show {x : Phys | ¬ x ≠ 0} = {0} by ext x; simp]
    unfold degreeGaussianMeasure
    exact measure_singleton _
  have hD := tendsto_integral_of_dominated_convergence
    (μ := degreeGaussianMeasure) (F := Q) (f := fun _ => (0 : ℝ))
    (fun x => g x ^ 2) (fun n => ?_) hg.integrable_sq (fun n => ?_) ?_
  · simpa only [integral_zero] using hD
  · have hs : ContDiff ℝ ∞ (annularBump n : ℝ → ℝ) := (annularBump n).contDiff
    have hc : Continuous (fun x : Phys => 1 - (annularBump n : ℝ → ℝ) ‖x‖) :=
      continuous_const.sub (hs.continuous.comp continuous_norm)
    exact (hc.aestronglyMeasurable.mul hg.aestronglyMeasurable).pow 2
  · refine ae_of_all _ fun x => ?_
    have h₀ : 0 ≤ 1 - (annularBump n : ℝ → ℝ) ‖x‖ := sub_nonneg.mpr (annularBump n).le_one
    have h₁ : 1 - (annularBump n : ℝ → ℝ) ‖x‖ ≤ 1 :=
      sub_le_self _ (annularBump n).nonneg
    change ‖((1 - (annularBump n : ℝ → ℝ) ‖x‖) * g x) ^ 2‖ ≤ g x ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
    simpa only [one_pow, one_mul] using
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀ h₁ 2) (sq_nonneg (g x))
  · filter_upwards [hne] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [annularBump_eventually_one (norm_pos_iff.mpr hx)] with n hn
    simp [Q, hn]

/-- One smooth radial cutoff supported in one annulus approximates every member of a finite family
of real Gaussian `L²` functions. -/
theorem gaussianFiniteFamily_annular_approx {ι : Type*}
    (I : Finset ι) (g : ι → Phys → ℝ)
    (hg : ∀ i ∈ I, MemLp (g i) 2 degreeGaussianMeasure) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℝ, ∃ ψ : ℝ → ℝ, 0 < a ∧ a < b ∧ ContDiff ℝ ∞ ψ ∧
      tsupport ψ ⊆ Icc a b ∧ (∀ t, 0 ≤ ψ t ∧ ψ t ≤ 1) ∧
      ∀ i ∈ I, (∫ x, ((1 - ψ ‖x‖) * g i x) ^ 2 ∂degreeGaussianMeasure) < ε := by
  have hAll : ∀ᶠ n in atTop, ∀ i ∈ I,
      (∫ x, ((1 - (annularBump n : ℝ → ℝ) ‖x‖) * g i x) ^ 2 ∂degreeGaussianMeasure) < ε :=
    (eventually_all_finset I).2 fun i hi =>
      (annularGaussian_tendsto (g i) (hg i hi)).eventually (Iio_mem_nhds hε)
  obtain ⟨n, hn⟩ := hAll.exists
  refine ⟨annularLower n, annularUpper n, annularBump n, ?_, ?_, (annularBump n).contDiff,
    annularBump_support n, fun _ => ⟨(annularBump n).nonneg, (annularBump n).le_one⟩, hn⟩
  · exact div_pos (inv_pos.mpr (annularScale_pos n)) (by norm_num)
  · have hr := annularScale_pos n
    have hi := inv_pos.mpr hr
    unfold annularLower annularUpper
    linarith

end ThermalCrystals.Ground
