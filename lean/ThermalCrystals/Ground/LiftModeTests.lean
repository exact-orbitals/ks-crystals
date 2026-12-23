module

public import ThermalCrystals.Ground.LiftRealModeMass
public import ThermalCrystals.Ground.MixedSobolevPointValue

/-! # The transverse form and forcing on the original solid-harmonic tests -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem radial_compact {n : ℕ} {η : ℝ → ℝ} (hc : HasCompactSupport η) :
    HasCompactSupport (fun x : Euclid n => η ‖x‖) := by
  obtain ⟨R,bound⟩ := hc.isBounded.subset_ball (0:ℝ)
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Euclid n) R) (fun x hx => ?_)
  apply image_eq_zero_of_notMem_tsupport
  intro h
  have hR := bound h
  have hn : R<‖x‖ := by simpa using hx
  simp only [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg x)] at hR
  linarith

omit [CompleteSpace F] in
theorem radial_integral (d : ℕ) (A : ℝ → F) :
    (∫ z : MixedSobolev.PartialWaveSpace d, A ‖z‖)=(partialWaveArea d).toReal • ∫ r in Ioi (0:ℝ), r^(2*d+2) • A r := by
  rw [integral_fun_norm_addHaar (volume : Measure (MixedSobolev.PartialWaveSpace d)) A]
  have area := (volume : Measure (MixedSobolev.PartialWaveSpace d)).toSphere_real_apply_univ
  change (partialWaveArea d).toReal = _ at area
  rw [area,mul_smul,Nat.cast_smul_eq_nsmul ℝ]
  simp [MixedSobolev.PartialWaveSpace]

end ThermalCrystals.Ground.LiftRegularity
