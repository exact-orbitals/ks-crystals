module

public import ThermalCrystals.Ground.OneHoleForm
public import ThermalCrystals.Ground.LiftedCuspSourceTest
public import ThermalCrystals.Ground.JointPotential
public import ThermalCrystals.Ground.AngularTensorKinetic
public import ThermalCrystals.Ground.MultiplierPeriodicSymbol
public import ThermalCrystals.Ground.TwoTagExteriorEnergy
public import ThermalCrystals.Ground.HeldFormToMode
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Algebra.Star.Unitary
public import ThermalCrystals.Ground.ColumnBallMass
public import ThermalCrystals.Ground.MixedSobolevPointValue
public import ThermalCrystals.Ground.TwoHoleLiftForms

/-! # The lifted profile of a masked one-tag column

A bounded operator on the spectator columns passes through the angular coefficient and the cusp
gauge, so the lifted mode of the masked chart column is the masked lifted profile. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground
open LiftRegularity ColumnRegularity SmoothMultiplier
attribute [local instance] InnerProductSpace.complexToReal

private theorem lift_coeff_on_ball {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (i : SphIdx) (b : H →L[ℂ] H) {R : ℝ}
    (P f : Phys → H) (hf : StronglyMeasurable f)
    (mass : MemLp f 2 ((volume : Measure Phys).restrict (ball 0 R)))
    (loc : ∀ᵐ x ∂volume, x ∈ ball 0 R → P x = b (f x)) :
    ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), r < R → angCoeff i P r = b (angCoeff i f r) := by
  let u := (ball (0 : Phys) R).indicator f
  have hu : StronglyMeasurable u := hf.indicator measurableSet_ball
  have m : MemLp u 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).2 mass
  have fin := (memLp_two_iff_lintegral m.aestronglyMeasurable).mp m
  filter_upwards [ae_memLp_sphereSlice hu fin,ae_sphere_of_ae loc,ae_restrict_mem measurableSet_Ioi]
    with r hs hp hpos hr
  have pos : 0 < r := hpos
  have inside (direction : sphere (0 : Phys) 1) : r • (direction : Phys) ∈ ball (0 : Phys) R := by
    have unit : ‖(direction : Phys)‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using direction.2
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg pos.le,unit,mul_one]
    exact hr
  have eq (direction : sphere (0 : Phys) 1) : u (r • (direction : Phys)) = f (r • (direction : Phys)) :=
    indicator_of_mem (inside direction) f
  have coeff : angCoeff i f r = angCoeff i u r := by
    unfold angCoeff
    exact integral_congr_ae (ae_of_all _ fun direction => congrArg (Yk i direction • ·) (eq direction).symm)
  rw [coeff]
  unfold angCoeff
  rw [← b.integral_comp_comm (integrable_Yk_smul i (integrable_of_memLp_sphere hs))]
  apply integral_congr_ae
  filter_upwards [hp] with direction hdir
  rw [hdir (inside direction),eq direction,ContinuousLinearMap.map_smul_of_tower]

/-- A bounded operator on the spectator columns passes through the angular moment of the chart
column on a ball. -/
theorem oneHole_lift_value_of_chart {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (d : ℕ) (a : Fin (2*d+1)) (Z : ℝ) {R : ℝ}
    (hR : 0 < R)
    (b : ColumnSpace (Λ.supercell l hl) (spectators M l) →L[ℂ]
      ColumnSpace (Λ.supercell l hl) (spectators M l))
    (P : Phys → ColumnSpace (Λ.supercell l hl) (spectators M l))
    (locality : ∀ᵐ x ∂volume, x ∈ ball 0 R → P x = b (E.chartColumn c x)) :
    ∀ᵐ X ∂(volume : Measure (MixedSobolev.PartialWaveSpace d)), X ∈ ball 0 R →
      cuspGauge (Z / ((d : ℝ) + 1)) X • (‖X‖⁻¹ ^ d • angCoeff ⟨d,a⟩ P ‖X‖) =
        b (oneHoleLiftedProfile E c Z d a X) := by
  have hm := E.chartColumn_stronglyMeasurable c
  have hsq : IntegrableOn (fun x => ‖E.chartColumn c x‖ ^ 2) (ball (0 : Phys) R) := by
    change IntegrableOn (fun x => E.rellichDensity
      (greenProjection (Λ.supercell l hl) (c + x))) (ball (0 : Phys) R)
    simpa only [one_mul] using (ball_mass_le_gauss E c 1 R hR).1
  have coeff := lift_coeff_on_ball ⟨d,a⟩ b (R := R) P (E.chartColumn c) hm
    ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable.restrict).2 hsq) locality
  filter_upwards [ae_norm_of_ae_radius d coeff] with X hX hx
  simp only [hX (mem_ball_zero_iff.mp hx), smul_smul, inv_pow, oneHoleLiftedProfile, oneHoleRadialMoment,
    ContinuousLinearMap.map_smul_of_tower, cuspGauge, twoHoleKappa]

end ThermalCrystals.Ground
