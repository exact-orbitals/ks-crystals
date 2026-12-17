import ThermalCrystals.Ground.TheoremJPi1Integrability
import ThermalCrystals.Ground.TheoremJRowsBasic

noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
open scoped ENNReal
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap

/-- Almost every receiver sphere carries an integrable slice of the original function. -/
theorem ae_slice {d : ℕ} {L : ℝ} {f : Chart d → ℂ} (hf : IntegrableOn f (ball 0 L)) :
    ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L),
      Integrable (fun ω : sphere (0 : Phys) 1 => f (z.1, ‖z.2‖ • (ω : Phys))) sphMeasure := by
  let p : Chart d × sphere (0 : Phys) 1 → Chart d :=
    fun q => (q.1.1, ‖q.1.2‖ • (q.2 : Phys))
  have hp : Measurable p := theoremJ_measurable_sphere_point
  have hmap : Measure.map p ((volume : Measure (Chart d)).prod sphMeasure) =
      sphMeasure univ • volume := by
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    rw [lintegral_map hF hp, lintegral_prod (fun x => F (p x)) (hF.comp hp).aemeasurable,
      lintegral_smul_measure, smul_eq_mul]
    exact theoremJ_lintegral_sphereAverage hF
  have hi : Integrable ((ball (0 : Chart d) L).indicator f)
      (Measure.map p ((volume : Measure (Chart d)).prod sphMeasure)) := by
    rw [hmap]
    exact ((integrable_indicator_iff measurableSet_ball).mpr hf).smul_measure (measure_ne_top _ _)
  filter_upwards [ae_restrict_of_ae (hi.comp_measurable hp).prod_right_ae,
    ae_restrict_mem measurableSet_ball] with z hs hz
  refine hs.congr (Eventually.of_forall fun ω => ?_)
  exact indicator_of_mem (theoremJ_sphere_point_mem_ball hz ω) f

/-- The continuous term and the integrable displacement can be projected separately. -/
theorem pi_add_ae {d : ℕ} {L : ℝ} {f g : Chart d → ℂ}
    (hf : ContinuousOn f (ball 0 L)) (hg : IntegrableOn g (ball 0 L)) :
    chartPi1 (fun z => f z + g z) =ᵐ[volume.restrict (ball 0 L)]
      fun z => chartPi1 f z + chartPi1 g z := by
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_slice hg] with z hz hs
  exact chartPi1_add_at (f := f) (g := g) (z := z)
    (theoremJ_slice_integrable_of_continuousOn hf hz) hs

end ThermalCrystals.Ground.JOrigin
