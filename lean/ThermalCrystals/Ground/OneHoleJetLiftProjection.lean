import ThermalCrystals.Ground.OneHoleJetLiftEnergy
import ThermalCrystals.Ground.OneHoleJetLiftTensor
import ThermalCrystals.Ground.OneHoleJetLiftMass

/-! # The regular source in the same gauged harmonic

The physical pole is radial and is removed exactly, before applying the
weighted projection inequality. In particular no weighted Hardy cost is
charged for a pole which disappears from the gauged equation.
-/

noncomputable section
open MeasureTheory Metric Filter Set
open scoped Topology ENNReal
namespace ThermalCrystals.Ground
open LiftRegularity ColumnEngine
open private LiftRegularity.realModeCoefficient_sub from ThermalCrystals.Ground.PhysicalModeRadialMultiplier
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

/-- Subtracting the pole after projection is the same as projecting the
regular row. This identifies the precise column in the gauge bridge. -/
theorem oneHole_lift_remove_pole (Z : ℝ) (P A : Column 3 H) (g : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN P (fun i => g i)) (d : ℕ) (a : Fin (2*d+1)) :
    jetColumn (fun X : PartialWaveSpace d =>
      normalizedRealMode d a (parentPrimaryPole Z P + A) X -
        (Z / ‖X‖) • (‖X‖⁻¹ ^ d • angCoeff ⟨d,a⟩ P ‖X‖)) =
      jetColumn (normalizedRealMode d a A) := by
  let B := parentPrimaryPole Z P
  let f := fun X : PartialWaveSpace d => normalizedRealMode d a (B + A) X -
    (Z / ‖X‖) • (‖X‖⁻¹ ^ d • angCoeff ⟨d,a⟩ P ‖X‖)
  have pole : ⇑B =ᵐ[volume] fun x => (Z / ‖x‖) • P x := by
    simpa only [div_eq_mul_inv, mul_smul] using parentPrimaryPole_ae Z P g weak
  have rad := realModeCoefficient_radial_mul ⟨d,a⟩ (fun r => Z/r) B P pole
  have sub := LiftRegularity.realModeCoefficient_sub ⟨d,a⟩ (B + A) B
  rw [add_sub_cancel_left] at sub
  have eq : normalizedRealMode d a A =ᵐ[volume] f := by
    filter_upwards [ae_lifted_radius d sub, ae_lifted_radius d rad] with X h s
    change ‖X‖⁻¹ ^ d • realModeCoefficient ⟨d,a⟩ A ‖X‖ =
      ‖X‖⁻¹ ^ d • realModeCoefficient ⟨d,a⟩ (B + A : Column 3 H) ‖X‖ -
        (Z / ‖X‖) • (‖X‖⁻¹ ^ d • realModeCoefficient ⟨d,a⟩ P ‖X‖)
    rw [h, smul_sub, s, smul_comm (‖X‖⁻¹ ^ d) (Z / ‖X‖)]
  have hA : MemLp (normalizedRealMode d a A) 2 volume := (realMode_form_mass d a A).1
  have hf : MemLp f 2 volume := MemLp.ae_eq eq hA
  apply Lp.ext
  exact (jetColumn_ae hf).trans (eq.symm.trans (jetColumn_ae hA).symm)

/-- A fixed test cutoff supported on the gauge plateau costs its
supremum. The lift constant is the physical polar area times the square
of the maximum of the cusp exponential on the ball. -/
theorem oneHole_lift_projected_cut_le (Z : ℝ) (hZ : 0 ≤ Z)
    (A : Column 3 H) (T : H →L[ℂ] H) (d : ℕ) (a : Fin (2*d+1))
    {R B : ℝ} (hB : 0 ≤ B)
    (mass : (∫⁻ x in ball (0 : Phys) R, ‖T (A x)‖ₑ ^ 2) ≤ ENNReal.ofReal B)
    (χ : Cutoff (2*d+3)) (plateau : ∀ X ∈ ball (0 : PartialWaveSpace d) R,
      ⇑χ =ᶠ[𝓝 X] fun _ => 1)
    (φ : Cutoff (2*d+3)) (inside : tsupport (⇑φ) ⊆ ball 0 R)
    {D : ℝ} (hφ : ∀ X, |φ X| ≤ D) :
    let κ := oneHoleCuspRate Z d
    let F := cuspSourceColumn κ χ (jetColumn (normalizedRealMode d a A))
    ‖cutColumn φ ((T.restrictScalars ℝ).compLpL 2 volume F)‖ ^ 2 ≤
      D ^ 2 * ((partialWaveArea d).toReal * Real.exp (κ * R) ^ 2 * B) := by
  intro κ F
  let K := T.restrictScalars ℝ
  let v := cutColumn φ (K.compLpL 2 volume F)
  let u := normalizedRealMode d a A
  have hu : MemLp u 2 volume := (realMode_form_mass d a A).1
  have eq : ∀ᵐ X ∂volume, X ∈ ball 0 R → F X =
      (Real.exp (κ * ‖X‖) * (‖X‖ ^ d)⁻¹) • angCoeff ⟨d,a⟩ A ‖X‖ := by
    filter_upwards [cuspSourceColumn_plateau κ χ (jetColumn u) (ball 0 R) plateau,
      jetColumn_ae hu] with X hx h hxR
    change cuspSourceColumn κ χ (jetColumn u) X = _
    rw [hx hxR, h]
    dsimp only [u, normalizedRealMode, cuspGauge]
    simp only [smul_smul, inv_pow, realModeCoefficient, angCoeff]
  have proj := gauged_harmonic_lift_weighted_mass_le (Lp.stronglyMeasurable A) T
    (oneHoleCuspRate_nonneg hZ d) ((Lp.memLp A).restrict (ball (0 : Phys) R)) d a
  have bnd := proj.trans (mul_le_mul' le_rfl mass)
  have intg : Integrable (fun X => ‖v X‖ ^ 2) volume :=
    (Lp.memLp v).integrable_norm_pow (by norm_num)
  have e : ‖v‖ ^ 2 = ∫ X, ‖v X‖ ^ 2 := by
    rw [← @inner_self_eq_norm_sq ℂ _ _ _ _ v, MeasureTheory.L2.inner_def,
      ← integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) v v)]
    exact integral_congr_ae (.of_forall fun X => @inner_self_eq_norm_sq ℂ _ _ _ _ (v X))
  have nn := ENNReal.toReal_nonneg (a := partialWaveArea d)
  have nn' : 0 ≤ D ^ 2 * ((partialWaveArea d).toReal * Real.exp (κ * R) ^ 2 * B) := by positivity
  change ‖v‖ ^ 2 ≤ _
  rw [e, ← ENNReal.ofReal_le_ofReal_iff nn',
    ofReal_integral_eq_lintegral_ofReal intg (.of_forall fun _ => sq_nonneg _),
    ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul nn, ENNReal.ofReal_toReal (partialWaveArea_ne_top d),
    ENNReal.ofReal_pow (Real.exp_pos _).le]
  refine le_trans ?_ (mul_le_mul' le_rfl bnd)
  rw [← lintegral_indicator measurableSet_ball,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [cutColumn_ae φ (K.compLpL 2 volume F), K.coeFn_compLpL F, eq] with X a₁ a₂ a₃
  change ENNReal.ofReal (‖cutColumn φ (K.compLpL 2 volume F) X‖ ^ 2) ≤ _
  rw [a₁, a₂]
  by_cases hx : X ∈ ball (0 : PartialWaveSpace d) R
  · rw [indicator_of_mem hx, a₃ hx, norm_smul, Real.norm_eq_abs, mul_pow,
      ENNReal.ofReal_mul (sq_nonneg _), ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (hφ X) 2)) le_rfl
  · have hz : φ X = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (inside h))
    simp [hz]

end ThermalCrystals.Ground
