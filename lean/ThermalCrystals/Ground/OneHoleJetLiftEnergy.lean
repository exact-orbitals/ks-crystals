import ThermalCrystals.Ground.OneHoleJetLiftStatements
import ThermalCrystals.Ground.PhysicalOriginalModeProjection
import ThermalCrystals.Ground.PhysicalCuspProjectedRows
import ThermalCrystals.Ground.PhysicalLiftedCuspRemainder
import ThermalCrystals.Ground.SlotPairingBound

/-! # One-hole first lift: from physical tensor tests to the gauged mode

The input equation lives in three physical dimensions. Its kinetic coefficient is
one half, the pole belongs to the ambient source, and the admissible spectator
directions need not exhaust the form fibre. The output uses the actual radial
coefficient and the pole-subtracted source, including at the lifted origin.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground
open LiftRegularity ColumnEngine GateKinetic
open private solid_chart_support from ThermalCrystals.Ground.PhysicalOriginalModeProjection
attribute [local instance] InnerProductSpace.complexToReal

section Projection
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

/-- The projected remainder is fixed by the original forcing and the original
column. Hardy supplies its integrability without a new assumption on the pole. -/
theorem oneHole_gauge_of_tensor_tests (I : F →L[ℝ] H) (inj : Function.Injective I)
    (D : F → Prop) (d : ℕ) (a : Fin (2*d+1)) (Z : ℝ) {R : ℝ} (hR : 0 < R)
    (χ : Cutoff (2*d+3)) (plateau : ∀ X ∈ ball (0 : PartialWaveSpace d) R,
      ⇑χ =ᶠ[𝓝 X] fun _ => 1)
    (u S : Column 3 F) (g : Fin 3 → Column 3 H) (G : Column 3 H)
    (weak : HasHilbertWeakGradientN (I.compLpL 2 volume u) (fun j => g j))
    (law : ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 R →
      ∀ z, D z → inner ℝ (∫ x, φ x • u x) z +
        (1/2 : ℝ) * inner ℝ (modeKinetic φ (fun i => g i)) (I z) =
        inner ℝ (∫ x, φ x • G x) (I z) + inner ℝ (∫ x, φ x • S x) z) :
    let mode := fun (f : Column 3 F) (X : PartialWaveSpace d) =>
      ‖X‖⁻¹ ^ d • realModeCoefficient ⟨d,a⟩ f ‖X‖
    let value := fun X : PartialWaveSpace d =>
      ‖X‖⁻¹ ^ d • angCoeff ⟨d,a⟩ (I.compLpL 2 volume u) ‖X‖
    let total := fun X : PartialWaveSpace d =>
      ‖X‖⁻¹ ^ d • realModeCoefficient ⟨d,a⟩ G ‖X‖
    let reg := fun X => total X - (Z / ‖X‖) • value X
    MemLp reg 2 volume ∧
      GaugedProjectedMode I D d Z R χ (jetColumn reg) (jetColumn (mode S)) (mode u) value := by
  intro mode value total reg
  obtain ⟨w, ht, hv, eqn⟩ := physical_mode_cartesian_equation_on D I d a u S g G weak hR
    (fun η sm cp sub => by
      let P := sphHarmPoly d a
      have pos : tsupport η ⊆ Ioi 0 := fun _ h => (sub h).1
      exact law (radTest η P) (contDiff_radTest sm pos cp P) (hasCompactSupport_radTest pos cp P)
        (solid_chart_support P sub))
  have full : MemLp total 2 volume := (realMode_form_mass d a G).1
  have rem : MemLp reg 2 volume := by
    refine MemLp.ae_eq ?_ (full.sub (energy_pole_mem (by omega) I w Z))
    filter_upwards [hv] with X hx
    exact congrArg (fun t => total X - (Z / ‖X‖) • t) hx
  refine ⟨rem, gauge_projected_mode_rows I inj D d Z R χ plateau w (mode u) value ht hv
    reg total (mode S) rem full (realMode_form_mass d a S).1 ?_ eqn⟩
  filter_upwards [hv] with X hx
  change total X = total X - (Z / ‖X‖) • value X + (Z / ‖X‖) • energyValue I w X
  rw [show energyValue I w X = value X from hx, sub_add_cancel]

end Projection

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

/-- A bounded spectator multiplier can be moved past the true chart moment
inside the ball. The chart column itself need only be locally square integrable. -/
theorem oneHole_lift_value_of_chart {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (d : ℕ) (a : Fin (2*d+1)) (Z : ℝ) {R : ℝ}
    (hR : 0 < R)
    (b : ColumnSpace (Λ.supercell l hl) (spectators M l) →L[ℂ]
      ColumnSpace (Λ.supercell l hl) (spectators M l))
    (P : Phys → ColumnSpace (Λ.supercell l hl) (spectators M l))
    (locality : ∀ᵐ x ∂volume, x ∈ ball 0 R → P x = b (E.chartColumn c x)) :
    ∀ᵐ X ∂(volume : Measure (PartialWaveSpace d)), X ∈ ball 0 R →
      cuspGauge (Z / ((d : ℝ) + 1)) X • (‖X‖⁻¹ ^ d • angCoeff ⟨d,a⟩ P ‖X‖) =
        b (oneHoleLiftedProfile E c Z d a X) := by
  have hm := E.chartColumn_stronglyMeasurable c
  have hsq : IntegrableOn (fun x => ‖E.chartColumn c x‖ ^ 2) (ball (0 : Phys) R) := by
    change IntegrableOn (fun x => E.rellichDensity
      (greenProjection (Λ.supercell l hl) (c + x))) (ball (0 : Phys) R)
    simpa only [one_mul] using (ball_mass_le_gauss E c 1 R hR).1
  have coeff := lift_coeff_on_ball ⟨d,a⟩ b (R := R) P (E.chartColumn c) hm
    ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable.restrict).2 hsq) locality
  filter_upwards [ae_lifted_radius d coeff] with X hX hx
  simp only [hX (mem_ball_zero_iff.mp hx), smul_smul, inv_pow, oneHoleLiftedProfile, oneHoleRadialMoment,
    ContinuousLinearMap.map_smul_of_tower, cuspGauge, oneHoleCuspRate]

end ThermalCrystals.Ground
