import ThermalCrystals.Ground.LiftRealModeMass
import ThermalCrystals.Ground.PartialWaveLiftDirichletPairing

/-! # The transverse form and forcing on the original solid-harmonic tests -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem radial_compact {n : ℕ} {η : ℝ → ℝ} (hc : HasCompactSupport η) :
    HasCompactSupport (fun x : Space n => η ‖x‖) := by
  obtain ⟨R,bound⟩ := hc.isBounded.subset_ball (0:ℝ)
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Space n) R) (fun x hx => ?_)
  apply image_eq_zero_of_notMem_tsupport
  intro h
  have hR := bound h
  have hn : R<‖x‖ := by simpa using hx
  simp only [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg x)] at hR
  linarith

private theorem radial_integral (d : ℕ) (A : ℝ → F) :
    (∫ z : PartialWaveSpace d, A ‖z‖)=(partialWaveArea d).toReal • ∫ r in Ioi (0:ℝ), r^(2*d+2) • A r := by
  rw [integral_fun_norm_addHaar (volume : Measure (PartialWaveSpace d)) A]
  have area := (volume : Measure (PartialWaveSpace d)).toSphere_real_apply_univ
  change (partialWaveArea d).toReal = _ at area
  rw [area,mul_smul,Nat.cast_smul_eq_nsmul ℝ]
  simp [PartialWaveSpace]

/-- A compact radial test pairs with the true transverse coefficient in the
lifted space exactly as the solid-harmonic test pairs with the physical column.
The proof also supplies both Bochner integrability assertions. -/
theorem physical_mode_test_integrals (d : ℕ) (Y : Fin (2*d+1)) (u : Column 3 F)
    (η : ℝ → ℝ) (hη : Continuous η) (hc : HasCompactSupport η) :
    let V := fun z : PartialWaveSpace d => ‖z‖⁻¹^d • realModeCoefficient ⟨d,Y⟩ u ‖z‖
    let Φ := fun x : Phys => η ‖x‖ * sphHarm d Y x
    Integrable (fun z => η ‖z‖ • V z) ∧ Integrable (fun x => Φ x • u x) ∧
      (∫ z, η ‖z‖ • V z)=(partialWaveArea d).toReal • ∫ x, Φ x • u x := by
  intro V Φ
  have l := ((realMode_form_mass d Y u).1.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    (hη.comp continuous_norm) (radial_compact hc)
  have p : Integrable (fun x => Φ x • u x) := ((Lp.memLp u).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    ((hη.comp continuous_norm).mul (continuous_sphHarm d Y)) ((radial_compact hc).mul_right)
  refine ⟨l,p,?_⟩
  change (∫ z : PartialWaveSpace d, (fun r => η r • r⁻¹^d • realModeCoefficient ⟨d,Y⟩ u r) ‖z‖)=_
  rw [radial_integral d (fun r => η r • r⁻¹^d • realModeCoefficient ⟨d,Y⟩ u r),integral_polar p]
  apply congrArg ((partialWaveArea d).toReal • ·)
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r (hr : 0<r)
  dsimp only
  have eq (ω : sphere (0:Phys) 1) :
      Φ (r • (ω:Phys)) • u (r • (ω:Phys)) = (η r*r^d) • (Yk ⟨d,Y⟩ ω • u (r • (ω:Phys))) := by
    simp only [Φ,norm_smul,Real.norm_eq_abs,abs_of_pos hr,norm_eq_of_mem_sphere ω,mul_one,
      sphHarm_smul,Yk,smul_smul,mul_assoc]
  simp_rw [eq]
  rw [integral_smul, realModeCoefficient,smul_smul,smul_smul,smul_smul]
  congr 1
  rw [show r^(2*d+2)=r^(d+2)*r^d by rw [←pow_add]; congr 1; omega, inv_pow]
  field_simp
  ring

end ThermalCrystals.Ground.LiftRegularity
