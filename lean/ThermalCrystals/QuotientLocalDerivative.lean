import ThermalCrystals.QuotientGaugeTransfer
import ThermalCrystals.QuotientPhysicalMeasure

/-! On a physical chart the positive Bloch phase converts Fourier covariant
derivatives to ordinary weak derivatives in the Lebesgue measure. -/
open MeasureTheory Complex Set
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace ThermalCrystals.Quotient

theorem norm_gaugePhase (k : Fin 3 → ℝ) (x : Phys) : ‖gaugePhase k x‖ = 1 := by
  simp [gaugePhase, Complex.norm_exp, Complex.re_sum, Complex.mul_re, Complex.mul_im]

theorem gauged_lift_memLp {F : Cell → ℂ} {p : ℝ≥0∞} (hF : MemLp F p μcell)
    (L : Lattice) (κ a : Fin 3 → ℝ) :
    MemLp (fun x => gaugePhase (L.momentum κ 0) x * L.lift F x) p
      (volume.restrict (chartWindow L a)) := by
  have hb := memLp_lift_window hF L a
  apply hb.mono ((gaugePhase_smooth _).continuous.aestronglyMeasurable.mul
    hb.aestronglyMeasurable)
  filter_upwards with x
  change ‖gaugePhase (L.momentum κ 0) x * L.lift F x‖ ≤ ‖L.lift F x‖
  rw [norm_mul, norm_gaugePhase, one_mul]

private theorem gauged_pair (L : Lattice) (k a : Fin 3 → ℝ) (F : Cell → ℂ)
    (φ : Phys → ℂ) (hs : tsupport φ ⊆ chartWindow L a) :
    (L.vol : ℂ) * inner2 F (chartTest L a (fun x => gaugePhase (-k) x * φ x)) =
      ∫ x, conj (gaugePhase k x * L.lift F x) * φ x := by
  change (L.vol : ℂ) * (∫ θ, conj (F θ) *
    ((fun x => gaugePhase (-k) x * φ x) (chartPoint L a θ)) ∂μcell) = _
  rw [integral_chart_test L a _ _ (tsupport_mul_subset_right.trans hs)]
  apply integral_congr_ae
  filter_upwards with x
  have hneg : conj (gaugePhase k x) = gaugePhase (-k) x := by
    simpa only [neg_neg] using conj_gaugePhase_neg (-k) x
  rw [map_mul, hneg]
  change conj (F (L.lift id x)) * _ = (_ * conj (F (L.lift id x))) * _
  ring

/-- The local L² representatives in the gauged equation are genuine
distributional derivatives, tested against arbitrary smooth compact supports. -/
theorem gauged_lift_weakDerivative (L : Lattice) (κ a : Fin 3 → ℝ) {f : Cell → ℂ}
    (hf : MemH1 f) (i : Fin 3) {φ : Phys → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ chartWindow L a) :
    (∫ x, conj (gaugePhase (L.momentum κ 0) x * L.lift (covGrad L κ hf i) x) * φ x) =
      -(∫ x, conj (gaugePhase (L.momentum κ 0) x * L.lift f x) * physicalPartial φ i x) := by
  let k := L.momentum κ 0
  let ψ := fun x => gaugePhase (-k) x * φ x
  have hp : ContDiff ℝ ∞ ψ := (gaugePhase_smooth (-k)).mul hφ
  have hpc : HasCompactSupport ψ := hc.mul_left
  have hps : tsupport ψ ⊆ chartWindow L a := tsupport_mul_subset_right.trans hs
  let hξ := chartTest_memH1 L a hp hpc hps
  have hd : tsupport (physicalPartial φ i) ⊆ chartWindow L a :=
    (tsupport_fderiv_apply_subset ℝ _).trans hs
  have h₂ : inner2 f (covGrad L κ hξ i) =
      inner2 f (chartTest L a (fun x => gaugePhase (-k) x * physicalPartial φ i x)) := by
    apply integral_congr_ae
    filter_upwards [covGrad_chartTest_ae L κ a hp hpc hps i] with θ hθ
    rw [hθ]
    exact congrArg (fun z : ℂ => conj (f θ) * z)
      (covariantPartial_inverseGauge k (hφ.differentiable (by simp)) i (chartPoint L a θ))
  rw [← gauged_pair L k a _ φ hs, ← gauged_pair L k a f _ hd,
    covGrad_integration_by_parts L κ hf hξ i, h₂, mul_neg]

end ThermalCrystals.Quotient
