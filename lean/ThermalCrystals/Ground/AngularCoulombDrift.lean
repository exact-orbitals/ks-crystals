module

public import ThermalCrystals.Ground.AngularFormPair

/-! # The tagged Coulomb pole and first order drift in the localized energy test -/

@[expose] public noncomputable section
open MeasureTheory Set
namespace ThermalCrystals.Ground.ColumnRegularity

/-- The attractive pole is bounded by the inverse-radius and mass terms in
the same localized section. The formula includes a zero nuclear charge. -/
theorem AngularEnergySection.pole_bound {H Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    {ny k : ℕ} {A : AngularEnergyFibre H Q ny} {a δ : ℝ} (D : AngularEnergySection A k a δ)
    {Z : ℝ} (hZ : 0 ≤ Z) :
    (∫ x : Phys, Z*(‖D.weighted x‖^2/‖x‖)) ≤ Z*Real.sqrt D.invEnergy*Real.sqrt D.mass := by
  have hi := (localizedTail_hardy k D.u D.J _ D.weighted_mem D.dx_mem D.dx_weak).1
  change Integrable (fun x : Phys => ‖D.weighted x‖^2/‖x‖^2) at hi
  let p := fun x : Phys => ‖D.weighted x‖/‖x‖
  have hw : MemLp D.weighted 2 (volume : Measure Phys) := D.weighted_mem
  have hp : MemLp p 2 (volume : Measure Phys) := by
    have hm : AEStronglyMeasurable p (volume : Measure Phys) :=
      (hw.aestronglyMeasurable.norm.aemeasurable.div (continuous_norm (E := Phys)).aemeasurable).aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq_norm hm).mpr
    simpa only [p,Real.norm_eq_abs,sq_abs,div_pow] using hi
  have hc := angular_integral_cauchy hp hw.norm
    (.of_forall fun x => div_nonneg (norm_nonneg _) (norm_nonneg _)) (.of_forall fun _ => norm_nonneg _)
  rw [integral_const_mul]
  have hmul (x : Phys) : p x*‖D.weighted x‖ = ‖D.weighted x‖^2/‖x‖ := by dsimp [p]; ring
  simp only [hmul,p,div_pow] at hc
  simpa only [invEnergy,mass,mul_assoc] using mul_le_mul_of_nonneg_left hc hZ

/-- The bare drift column is the localized derivative minus the derivative of the
multiplier. The cross term has the same cutoff in `y` as in the localization formula. -/
theorem angular_drift_localization {M Y I d ζ : ℝ} (hM : 0 ≤ M) (hI : 0 ≤ I)
    (h : -d ≤ ζ*Real.sqrt M*(Real.sqrt Y+Real.sqrt I)) :
    -d ≤ ζ*Real.sqrt Y*Real.sqrt M + I/2 + ζ^2/2*M := by
  have hs := sq_nonneg (Real.sqrt I-ζ*Real.sqrt M)
  nlinarith only [h,hs,Real.sq_sqrt hI,congrArg (ζ^2 * ·) (Real.sq_sqrt hM)]

/-- Integrated signed drift pairing when the two L² columns represent the localized
directional y derivative and its cutoff derivative. Only the size of the physical
unit radial velocity, which may vary with y, enters the norm bounds. -/
theorem angular_drift_pair {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (u v c : Ω → H)
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (hc : MemLp c 2 μ) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    -(ζ* ∫ x, (inner ℂ (u x) (v x-c x)).re ∂μ) ≤
      ζ*Real.sqrt (∫ x, ‖v x‖^2 ∂μ)*Real.sqrt (∫ x, ‖u x‖^2 ∂μ) +
      (∫ x, ‖c x‖^2 ∂μ)/2 + ζ^2/2*(∫ x, ‖u x‖^2 ∂μ) := by
  apply angular_drift_localization (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  have h₁ := angular_integral_cauchy hu.norm hv.norm (.of_forall fun _ => norm_nonneg _) (.of_forall fun _ => norm_nonneg _)
  have h₂ := angular_integral_cauchy hu.norm hc.norm (.of_forall fun _ => norm_nonneg _) (.of_forall fun _ => norm_nonneg _)
  have hpair (x : Ω) : -(inner ℂ (u x) (v x-c x)).re ≤ ‖u x‖*‖v x‖+‖u x‖*‖c x‖ := by
    have ht := (neg_le_abs (inner ℂ (u x) (v x-c x)).re).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (u x) (v x-c x)))
    exact ht.trans (by simpa only [mul_add] using mul_le_mul_of_nonneg_left (norm_sub_le (v x) (c x)) (norm_nonneg (u x)))
  have huvc : Integrable (fun x => (inner ℂ (u x) (v x-c x)).re) μ := by
    refine (L2.integrable_inner (𝕜 := ℂ) (hu.toLp u) ((hv.sub hc).toLp (v-c))).re.congr ?_
    filter_upwards [hu.coeFn_toLp,(hv.sub hc).coeFn_toLp] with x hx hy
    simp only [hx,hy,Pi.sub_apply]
    rfl
  have huv : Integrable (fun x => ‖u x‖*‖v x‖) μ := hu.norm.integrable_mul hv.norm
  have huc : Integrable (fun x => ‖u x‖*‖c x‖) μ := hu.norm.integrable_mul hc.norm
  have hInt : (∫ x, -(inner ℂ (u x) (v x-c x)).re ∂μ) ≤ ∫ x, ‖u x‖*‖v x‖+‖u x‖*‖c x‖ ∂μ :=
    integral_mono_ae huvc.neg (huv.add huc) (.of_forall hpair)
  rw [integral_neg, integral_add huv huc] at hInt
  have h := mul_le_mul_of_nonneg_left (hInt.trans (add_le_add h₁ h₂)) hζ
  linarith

end ThermalCrystals.Ground.ColumnRegularity
