import ThermalCrystals.Ground.PartialWaveLiftKinetic
import ThermalCrystals.Ground.LiftChartEnergy

/-! # The fixed harmonic of the actual real transverse form column -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal InnerProductSpace Topology
namespace ThermalCrystals.Ground.LiftRegularity

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The harmonic is real, so its angular coefficient acts directly on the real
Hilbert realization of the transverse form. -/
def realModeCoefficient (k : SphIdx) (u : Phys → F) (r : ℝ) : F :=
  ∫ ω : sphere (0:Phys) 1, Yk k ω • u (r • (ω:Phys)) ∂sphMeasure

private theorem measurable_coeff (k : SphIdx) {u : Phys → F} (hu : StronglyMeasurable u) :
    StronglyMeasurable (realModeCoefficient k u) := by
  have h : StronglyMeasurable (fun p : ℝ × sphere (0:Phys) 1 => Yk k p.2 • u (p.1 • (p.2:Phys))) :=
    ((continuous_Yk k).comp (continuous_subtype_val.comp continuous_snd)).stronglyMeasurable.smul
      (hu.comp_measurable measurable_smul_sphere)
  exact h.integral_prod_right'

private theorem coeff_bound (k : SphIdx) (u : Phys → F) (r : ℝ) (sm : StronglyMeasurable u) :
    ‖realModeCoefficient k u r‖ₑ^2 ≤ ∫⁻ ω : sphere (0:Phys) 1, ‖u (r • (ω:Phys))‖ₑ^2 ∂sphMeasure := by
  let y := fun ω : sphere (0:Phys) 1 => ‖Yk k ω‖ₑ
  let v := fun ω : sphere (0:Phys) 1 => ‖u (r • (ω:Phys))‖ₑ
  have unit : (∫⁻ ω, y ω ^ (2:ℝ) ∂sphMeasure)=1 := by
    have z := lintegral_enorm_sq_one_Yk k.1 k.2 (1:ℂ)
    simpa only [y,Yk,eNorm_smul,eNorm_one,mul_one,one_pow,ENNReal.rpow_two] using z
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq sphMeasure Real.HolderConjugate.two_two
    ((continuous_Yk k).comp continuous_subtype_val).eNorm.aemeasurable
    ((sm.comp_measurable (measurable_subtype_coe.const_smul r)).eNorm.aemeasurable)
  change (∫⁻ ω, y ω*v ω ∂sphMeasure) ≤ (∫⁻ ω, y ω^(2:ℝ) ∂sphMeasure)^(1/(2:ℝ)) *
    (∫⁻ ω, v ω^(2:ℝ) ∂sphMeasure)^(1/(2:ℝ)) at h
  rw [unit,ENNReal.one_rpow,one_mul] at h
  have t : ‖realModeCoefficient k u r‖ₑ ≤ ∫⁻ ω, y ω*v ω ∂sphMeasure := by
    simpa only [realModeCoefficient,eNorm_smul,y,v] using eNorm_integral_le_lintegral_eNorm
      (μ:=sphMeasure) (fun ω : sphere (0:Phys) 1 => Yk k ω • u (r • (ω:Phys)))
  have sq := pow_le_pow_left' (t.trans h) 2
  have cancel (c : ℝ≥0∞) : (c^(1/(2:ℝ)))^2=c := by
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  rw [cancel] at sq
  simpa only [v,ENNReal.rpow_two] using sq

/-- The lifted form-valued section is square integrable with the same sphere-area
normalization as the ambient lift, even if the form column has no form-valued x derivative. -/
theorem realMode_form_mass (d : ℕ) (Y : Fin (2*d+1)) (u : Column 3 F) :
    let f := fun z : PartialWaveSpace d => ‖z‖⁻¹^d • realModeCoefficient ⟨d,Y⟩ u ‖z‖
    MemLp f 2 volume ∧ (∫⁻ z, ‖f z‖ₑ^2) ≤ partialWaveArea d * ∫⁻ x, ‖u x‖ₑ^2 := by
  intro f
  let a := realModeCoefficient ⟨d,Y⟩ u
  have sm := measurable_coeff ⟨d,Y⟩ (Lp.stronglyMeasurable u)
  have meas : StronglyMeasurable f := (measurable_norm.inv.pow_const d).stronglyMeasurable.smul
    (sm.comp_measurable measurable_norm)
  have eql : (∫⁻ z, ‖f z‖ₑ^2) = partialWaveArea d * ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^2)*‖a r‖ₑ^2 := by
    have sc : StronglyMeasurable (fun r => (‖a r‖:ℂ)) := Complex.continuous_ofReal.comp_stronglyMeasurable sm.norm
    have cast (t : F) : ‖(‖t‖:ℂ)‖ₑ=‖t‖ₑ := by simp only [← ofReal_norm,Complex.norm_real,norm_norm]
    simpa only [f,a,eNorm_smul,cast] using partialWave_rescaled_lintegral d sc
  have bd : (∫⁻ z, ‖f z‖ₑ^2) ≤ partialWaveArea d * ∫⁻ x, ‖u x‖ₑ^2 := by
    rw [eql,lintegral_polar_radial ((Lp.stronglyMeasurable u).eNorm.pow_const 2)]
    exact mul_le_mul_right (lintegral_mono (fun r => mul_le_mul_right (coeff_bound ⟨d,Y⟩ u r (Lp.stronglyMeasurable u)) _)) _
  exact ⟨(memLp_two_iff_lintegral meas.aestronglyMeasurable).mpr (bd.trans_lt
    (ENNReal.mul_lt_top (partialWaveArea_ne_top d).lt_top
      ((memLp_two_iff_lintegral (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)))),bd⟩

/-- A full-measure statement about positive radii transfers to the lifted space. -/
theorem ae_lifted_radius (d : ℕ) {P : ℝ → Prop} (h : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), P r) :
    ∀ᵐ z ∂(volume : Measure (PartialWaveSpace d)), P ‖z‖ := by
  obtain ⟨N,sub,mN,zero⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  let M := (fun z : PartialWaveSpace d => ‖z‖) ⁻¹' N
  have mM : MeasurableSet M := measurable_norm mN
  have hN : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), r∉N := by
    rw [ae_iff]
    simpa using zero
  have t : volume M=0 := by
    rw [← lintegral_indicator_one mM]
    change (∫⁻ z : PartialWaveSpace d, N.indicator (1 : ℝ → ℝ≥0∞) ‖z‖)=0
    rw [partialWave_lintegral_radial d (measurable_one.indicator mN)]
    have eq : (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^(2*d+2))*N.indicator (1 : ℝ → ℝ≥0∞) r)=0 := by
      apply (lintegral_eq_zero_iff' (by fun_prop)).mpr
      filter_upwards [hN] with r hr
      simp [hr]
    rw [eq,mul_zero]
  exact ae_iff.mpr (measure_mono_null (fun z hz => sub hz) t)

end ThermalCrystals.Ground.LiftRegularity
