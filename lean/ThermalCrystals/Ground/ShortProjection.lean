import ThermalCrystals.Ground.TheoremJPi1Integrability

/-! The first angular projection has a uniform square-mass bound on chart balls. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
open scoped ENNReal
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap

private theorem sphere_average_sq {v : sphere (0 : Phys) 1 → ℝ≥0∞}
    (hv : Measurable v) :
    (∫⁻ ω, v ω ∂sphMeasure) ^ 2 ≤ sphMeasure univ * ∫⁻ ω, v ω ^ 2 ∂sphMeasure := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq sphMeasure Real.HolderConjugate.two_two
    (f := fun _ => 1) aemeasurable_const hv.aemeasurable
  have cancel (c : ℝ≥0∞) : (c ^ (1 / (2 : ℝ))) ^ 2 = c := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hs := pow_le_pow_left' h 2
  rw [mul_pow, cancel, cancel] at hs
  simpa only [Pi.mul_apply, one_mul, ENNReal.rpow_two, one_pow, lintegral_const] using hs

/-- Apply the spherical estimate to a measurable version of the zero extension.
Every sphere sampled at an interior point stays in the same chart ball. -/
theorem projection_mass {d : ℕ} {L : ℝ} :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ f : Chart d → ℂ,
      AEStronglyMeasurable f (volume.restrict (ball 0 L)) →
      AEStronglyMeasurable (chartPi1 f) (volume.restrict (ball 0 L)) ∧
      (∫⁻ z in ball (0 : Chart d) L, ‖chartPi1 f z‖ₑ ^ 2) ≤
        K * (∫⁻ z in ball (0 : Chart d) L, ‖f z‖ₑ ^ 2) := by
  let A := ENNReal.ofReal (3 * (Classical.choose exists_dipole_harmonic_bound) ^ 2)
  have hA : A ^ 2 ≠ ⊤ := by
    rw [sq]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hS : sphMeasure univ ≠ ⊤ := measure_ne_top _ _
  have hK := ENNReal.mul_ne_top hA hS
  refine ⟨A ^ 2 * sphMeasure univ * sphMeasure univ, ENNReal.mul_ne_top hK hS, ?_⟩
  intro f hf
  let U := ball (0 : Chart d) L
  let F := U.indicator f
  have hF : AEStronglyMeasurable F volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr hf
  let G := hF.mk F
  have hG : StronglyMeasurable G := hF.stronglyMeasurable_mk
  have eq : F =ᵐ[volume] G := hF.ae_eq_mk
  have eπ : chartPi1 f =ᵐ[volume.restrict U] chartPi1 G := by
    filter_upwards [ae_restrict_of_ae (chartPi1_ae_congr eq),
      ae_restrict_mem measurableSet_ball] with z he hz
    refine Eq.trans ?_ he
    unfold chartPi1
    refine partialWave_congr_sphere 1 fun ω => ?_
    have hmem : ((z.1, ‖z.2‖ • (ω : Phys)) : Chart d) ∈ U := by
      unfold U
      rw [mem_ball_zero_iff, chart_norm_sphere_point]
      exact mem_ball_zero_iff.mp hz
    simp only [F, Set.indicator_of_mem hmem]
  refine ⟨(chartPi1_aestronglyMeasurable hG.aestronglyMeasurable).restrict.congr eπ.symm,?_⟩
  have mass : (∫⁻ z, ‖G z‖ₑ ^ 2) = ∫⁻ z in U, ‖f z‖ₑ ^ 2 := by
    rw [← lintegral_indicator (show MeasurableSet U from measurableSet_ball)]
    apply lintegral_congr_ae
    filter_upwards [eq] with z he
    rw [← he]
    by_cases hz : z ∈ U <;> simp [F, hz]
  have avg := theoremJ_lintegral_sphereAverage (hG.eNorm.pow_const (2 : ℕ))
  refine le_trans (le_of_eq (lintegral_congr_ae
    (eπ.mono fun z hz => congrArg (fun x : ℂ => ‖x‖ₑ ^ 2) hz))) ?_
  rw [← mass,
    mul_assoc (A ^ 2 * sphMeasure univ), ← avg, ← lintegral_const_mul' _ _ hK]
  refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun z => ?_)
  refine (pow_le_pow_left' (chartPi1_enorm_le G z) 2).trans ?_
  rw [mul_pow, mul_assoc]
  have hm : Measurable fun ω : sphere (0 : Phys) 1 =>
      ‖G (z.1, ‖z.2‖ • (ω : Phys))‖ₑ :=
    hG.eNorm.comp (measurable_const.prodMk (measurable_subtype_coe.const_smul ‖z.2‖))
  exact mul_le_mul' le_rfl (sphere_average_sq hm)

end ThermalCrystals.Ground.JOrigin
