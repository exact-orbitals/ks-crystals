module

public import ThermalCrystals.Ground.PartialWaveLiftDomain
public import ThermalCrystals.Ground.AngularCoefficientRotation
public import ThermalCrystals.Ground.PartialWaveRadialGradient
public import ThermalCrystals.Ground.LiftChartEnergy
public import ThermalCrystals.Ground.MixedSobolevPointValue

/-! # The fixed harmonic of the real transverse form column -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal InnerProductSpace Topology
namespace ThermalCrystals.Ground.LiftRegularity

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The harmonic is real, so its angular coefficient acts directly on the real
Hilbert realization of the transverse form. -/
def realModeCoefficient (k : SphIdx) (u : Phys → F) (r : ℝ) : F :=
  ∫ ω : sphere (0:Phys) 1, Yk k ω • u (r • (ω:Phys)) ∂sphMeasure

/-- A full-measure statement about positive radii transfers to the lifted space. -/
theorem ae_norm_of_ae_radius (d : ℕ) {P : ℝ → Prop} (h : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), P r) :
    ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d)), P ‖z‖ := by
  obtain ⟨N,sub,mN,zero⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  let M := (fun z : MixedSobolev.PartialWaveSpace d => ‖z‖) ⁻¹' N
  have mM : MeasurableSet M := measurable_norm mN
  have hN : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), r∉N := by
    rw [ae_iff]
    simpa using zero
  have t : volume M=0 := by
    rw [← lintegral_indicator_one mM]
    change (∫⁻ z : MixedSobolev.PartialWaveSpace d, N.indicator (1 : ℝ → ℝ≥0∞) ‖z‖)=0
    rw [partialWave_lintegral_radial d (measurable_one.indicator mN)]
    have eq : (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^(2*d+2))*N.indicator (1 : ℝ → ℝ≥0∞) r)=0 := by
      apply (lintegral_eq_zero_iff' (by fun_prop)).mpr
      filter_upwards [hN] with r hr
      simp [hr]
    rw [eq,mul_zero]
  exact ae_iff.mpr (measure_mono_null (fun z hz => sub hz) t)

end ThermalCrystals.Ground.LiftRegularity
