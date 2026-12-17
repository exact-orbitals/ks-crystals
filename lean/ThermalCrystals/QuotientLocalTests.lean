import ThermalCrystals.QuotientLocalGauge

open MeasureTheory Filter Set Topology Complex Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace ThermalCrystals.Quotient

/-- Local test, extended to the entire torus by selecting the chart representative. -/
def chartTest (L : Lattice) (a : Fin 3 → ℝ) (φ : Phys → ℂ) : Cell → ℂ :=
  φ ∘ chartPoint L a

theorem chartTest_memLp (L : Lattice) (a : Fin 3 → ℝ) {φ : Phys → ℂ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) {p : ℝ≥0∞} : MemLp (chartTest L a φ) p μcell := by
  obtain ⟨C,hC⟩ := hφ.bounded_above_of_compact_support hc
  exact MemLp.of_bound (hφ.measurable.comp (measurable_chartPoint L a)).aestronglyMeasurable C
    (Eventually.of_forall fun θ => hC _)

theorem coeff_chartTest (L : Lattice) (a : Fin 3 → ℝ) {φ : Phys → ℂ}
    (hs : tsupport φ ⊆ chartWindow L a) (n : Fin 3 → ℤ) :
    (L.vol : ℂ) * coeff (chartTest L a φ) n =
      ∫ x, L.lift (fun θ => UnitAddTorus.mFourier (-n) θ) x * φ x :=
  integral_chart_test L a _ _ hs

theorem physicalPartial_continuous {φ : Phys → ℂ} (hφ : ContDiff ℝ ∞ φ) (i : Fin 3) :
    Continuous (physicalPartial φ i) := by
  exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

theorem coeff_chartTest_partial (L : Lattice) (a : Fin 3 → ℝ) {φ : Phys → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ chartWindow L a)
    (i : Fin 3) (n : Fin 3 → ℤ) :
    coeff (chartTest L a (physicalPartial φ i)) n =
      (Complex.I * (L.momentum 0 n i : ℂ)) * coeff (chartTest L a φ) n := by
  let e : Phys → ℂ := L.lift (fun θ => UnitAddTorus.mFourier (-n) θ)
  let v : Phys := EuclideanSpace.single i 1
  have he : ContDiff ℝ ∞ e := Uniqueness.contDiff_lift_mFourier L (-n)
  have hdm (x : Phys) : fderiv ℝ e x v = -(Complex.I * (L.momentum 0 n i : ℂ)) * e x := by
    rw [show fderiv ℝ e x v = _ from Uniqueness.fderiv_lift_mFourier L (-n) x i]
    have hneg : L.momentum 0 (-n) i = -L.momentum 0 n i := by
      simp only [Lattice.momentum, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Pi.neg_apply, Int.cast_neg, Pi.zero_apply, add_zero, mul_neg, Finset.sum_neg_distrib]
    rw [hneg, Complex.ofReal_neg, mul_neg]
  have hint1 : Integrable (fun x => fderiv ℝ e x v * φ x) := by
    exact (((he.continuous_fderiv (by simp)).clm_apply continuous_const).mul hφ.continuous
      ).integrable_of_hasCompactSupport hc.mul_left
  have hint2 : Integrable (fun x => e x * fderiv ℝ φ x v) :=
    (he.continuous.mul (physicalPartial_continuous hφ i)).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v).mul_left
  have hint3 : Integrable (fun x => e x * φ x) :=
    (he.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    hint1 hint2 hint3 (fun x _ => he.differentiable (by simp) x)
    (fun x _ => hφ.differentiable (by simp) x)
  have hd : tsupport (physicalPartial φ i) ⊆ chartWindow L a :=
    (tsupport_fderiv_apply_subset ℝ v).trans hs
  apply mul_left_cancel₀ (show (L.vol : ℂ) ≠ 0 by exact_mod_cast (abs_ne_zero.mpr L.det_ne_zero))
  rw [coeff_chartTest L a hd, mul_left_comm (L.vol : ℂ), coeff_chartTest L a hs]
  change (∫ x, e x * fderiv ℝ φ x v) = _ * ∫ x, e x * φ x
  rw [hibp]
  simp_rw [hdm, mul_assoc]
  rw [integral_const_mul, neg_mul, neg_neg, mul_assoc]

end ThermalCrystals.Quotient
