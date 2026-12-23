module

public import ThermalCrystals.Ground.AngularProjection
public import ThermalCrystals.Ground.MixedSobolevPointValue

/-!
# The fixed-harmonic partial-wave lift

For a unit spherical harmonic of degree `d`, the solid harmonic times a radial profile
`V` on three-space has the same radial squared norm as `V` on `(2d+3)`-space, up to
the surface area of its unit sphere. All spaces below use ordinary Euclidean volume.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground

/-- Surface area in the target dimension, for ordinary Euclidean volume. -/
def partialWaveArea (d : ℕ) : ℝ≥0∞ :=
  (volume : Measure (MixedSobolev.PartialWaveSpace d)).toSphere univ

theorem partialWaveArea_ne_zero (d : ℕ) : partialWaveArea d ≠ 0 := by
  exact fun h => (volume : Measure (MixedSobolev.PartialWaveSpace d)).toSphere_ne_zero
    (Measure.measure_univ_eq_zero.mp h)

theorem partialWaveArea_ne_top (d : ℕ) : partialWaveArea d ≠ ∞ :=
  measure_ne_top _ _

/-- Polar integration of a nonnegative radial profile in the lifted dimension. -/
theorem partialWave_lintegral_radial (d : ℕ) {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x : MixedSobolev.PartialWaveSpace d, G ‖x‖ = partialWaveArea d *
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (2*d+2)) * G r := by
  let E := MixedSobolev.PartialWaveSpace d
  let μ : Measure E := volume
  have h0 : MeasurableSet ({0}ᶜ : Set E) := (measurableSet_singleton 0).compl
  let F : sphere (0 : E) 1 × Ioi (0 : ℝ) → ℝ≥0∞ := fun p => G p.2
  have hF : Measurable F := hG.comp (measurable_subtype_coe.comp measurable_snd)
  have hdim : Module.finrank ℝ E - 1 = 2*d+2 := by simp [E, MixedSobolev.PartialWaveSpace]
  have hpres := μ.measurePreserving_homeomorphUnitSphereProd
  rw [hdim] at hpres
  calc
    ∫⁻ x : E, G ‖x‖ = ∫⁻ x : ({0}ᶜ : Set E), G ‖(x : E)‖ ∂(μ.comap (↑)) := by
      rw [lintegral_subtype_comap h0 (fun x : E => G ‖x‖), restrict_compl_singleton]
    _ = ∫⁻ p, F p ∂μ.toSphere.prod (Measure.volumeIoiPow (2*d+2)) := by
      simpa [F] using hpres.lintegral_comp_emb (Homeomorph.measurableEmbedding _) F
    _ = partialWaveArea d * ∫⁻ r, G r ∂(Measure.volumeIoiPow (2*d+2)) := by
      rw [lintegral_prod _ hF.aemeasurable]
      simp [F, partialWaveArea, μ, E, mul_comm]
    _ = _ := by
      congr 1
      rw [Measure.volumeIoiPow]
      have hm : Measurable (fun r : Ioi (0 : ℝ) => G (r : ℝ)) := hG.comp measurable_subtype_coe
      exact (lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm).trans
        (lintegral_subtype_comap measurableSet_Ioi (fun r : ℝ => ENNReal.ofReal (r^(2*d+2)) * G r))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem lintegral_enorm_sq_one_Yk (d : ℕ) (Y : Fin (2*d+1)) (v : H) :
    ∫⁻ ω : sphere (0 : Phys) 1, ‖sphHarm d Y ω • v‖ₑ ^ 2 ∂sphMeasure = ‖v‖ₑ ^ 2 := by
  classical
  simpa [Pi.single_apply, Finset.sum_ite_eq', Finset.sum_ite_eq,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, apply_ite] using
    lintegral_enorm_sq_sum_Yk d (Pi.single Y v)

end ThermalCrystals.Ground
