module

public import ThermalCrystals.Ground.AveragedRotationCentreBound
public import ThermalCrystals.Ground.AveragedRotationCentreFubini
public import ThermalCrystals.Ground.AveragedRotationWeights
public import ThermalCrystals.Ground.AveragedRotationTrialIntegrability

/-! # Contact estimate for the cut-off trial

The variational inequality for the rotated trial, averaged over centres and orientations, and the
resulting bound on the contact. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace ThermalCrystals.Ground.AveragedRotation

open Interacting Transport

private theorem cutoff_integrable (ψ : Phys → ℝ) (c : Phys) {D : ℝ} (hD : 0 < D)
    (hψ : Continuous ψ) (hsupp : ∀ x, ψ x ≠ 0 → ‖x‖ < 1) :
    Integrable (fun x => ψ (D⁻¹ • (x - c))) := by
  have hShift : Continuous (fun x : Phys => x - c) :=
    continuous_id.sub (continuous_const (y := c))
  have hScale : Continuous (fun _ : Phys => D⁻¹) := continuous_const
  have hCont : Continuous (fun x : Phys => ψ (D⁻¹ • (x - c))) :=
    hψ.comp (hScale.smul hShift)
  have hComp : HasCompactSupport (fun x : Phys => ψ (D⁻¹ • (x - c))) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c D) ?_
    intro x hx
    apply mem_closedBall_iff_norm.mpr
    have h := hsupp _ hx
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hD.le), ← div_eq_inv_mul] at h
    have hxD : ‖x - c‖ < 1 * D := (div_lt_iff₀ hD).mp h
    simpa only [one_mul] using hxD.le
  exact hCont.integrable_of_hasCompactSupport hComp

set_option maxHeartbeats 1000000 in
/-- For a suitable cutoff constant `K` the cutoff keeps half of the mass, and the averaged
increment of the combined potential under the local rotations is at most
`Ctrial * D ^ (14 / 5)`. -/
theorem cutoffTrial_average_le {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys}
    (T : SurvivingTrace M c) {ψ : Phys → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψ₀ : ∀ x, 0 ≤ ψ x)
    (hSupp : ∀ x, ψ x ≠ 0 → 1 / 2 < ‖x‖ ∧ ‖x‖ < 1)
    {f : Phys → ℝ} (hf : ContDiff ℝ 2 f)
    (hrad : ∀ x y : Phys, ‖x‖ = ‖y‖ → f x = f y)
    (hoff : ∀ z, 1 ≤ ‖z‖ → f z = 0)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ) (hRange : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1)
    (hOne : ∀ s ≤ 1, χ s = 1) (hOff : ∀ s, 2 ≤ s → χ s = 0)
    {Bχ : ℝ} (hχ' : ∀ s, |deriv χ s| ≤ Bχ) :
    ∃ K Ctrial : ℝ, 0 < K ∧ 0 ≤ Ctrial ∧
      ∀ t : ℝ, 0 < t → t ≤ T.a → t ≤ 1 → ∀ᶠ D : ℝ in atTop, ∀ᶠ j in atTop,
        let l := T.G.size j
        let hl := T.G.size_pos j
        let E := T.G.ensemble j
        let S := Λ.supercell l hl
        let n := spectators M l
        let w := FieldWeightedJets.normalizeColumn (oneHoleMaskedTrace E c (centreCharge M c) T.δ T.m (T.i j))
        let F := fun p : ColumnIndex n => restoredFieldEnergy E T.η T.a D c p.2.2
        let v := FieldWeightedJets.normalizeColumn (spectatorMul S n (fun p => χ (F p / (K * D ^ 3))) w)
        let ψD := fun x : Phys => ψ (D⁻¹ • (x - c))
        let ℓ := D ^ (4 / 5 : ℝ)
        let d := twistDisplacement ℓ t f
        (ENNReal.ofReal (1 / 2 : ℝ) ≤ ∫⁻ p in {p | F p ≤ K * D ^ 3}, ‖w p‖ₑ ^ 2
          ∂columnMeasure S n) ∧
        ∀ (ρ : Cell → ℝ), Measurable ρ → IsColumnDensity S v ρ →
        ∀ (g : GreenLocalRepresentative S E.cell.green), g.value = E.greenRep →
        let ρv := fun x : Phys => ρ (reducePosition S x)
        let U := heldPotential M l hl g.value c
        Integrable (fun p : Phys × (RotationGroup × Phys) =>
          (ψD (p.2.2 - ℓ • rotationAction p.2.1 p.1) * ρv p.2.2) *
            rotationIncrement U (rotationAction p.2.1 (d p.1)) p.2.2)
          ((volume.restrict (ball (0 : Phys) 1)).prod (rotationHaar.prod volume)) →
        (∫ z in ball (0 : Phys) 1, ∫ ω,
          (∫ x, (ψD (x - ℓ • rotationAction ω z) * ρv x) *
            rotationIncrement U (rotationAction ω (d z)) x) ∂rotationHaar) ≤
          Ctrial * D ^ (14 / 5 : ℝ) := by
  obtain ⟨K, P, Q, hK, hP, hQ, hCentre⟩ :=
    cutoffTrial_compact_twist_centre_bound T hSupp hf hrad hoff χ hχ hRange hOne hOff hχ'
  let Cψ := ∫ x, ψ x
  have hCψ : 0 ≤ Cψ := integral_nonneg hψ₀
  refine ⟨K, Cψ * (P + Q), hK, by positivity, ?_⟩
  intro t ht htA ht1
  filter_upwards [hCentre t ht htA, eventually_ge_atTop (1 : ℝ)] with D hCentreD hD
  filter_upwards [hCentreD] with j hCentrej
  intro l hl E S n w F v ψD ℓ d
  obtain ⟨hGood, hPoint⟩ := hCentrej
  refine ⟨hGood, ?_⟩
  intro ρ hρm hρ g hg ρv U hMoving
  have hD₀ := zero_lt_one.trans_le hD
  have hMass : (∫ x, ψD x) ≤ Cψ * D ^ 3 :=
    ((Crowding.scaled_integral ψ hD₀ c).trans (mul_comm (D ^ 3) Cψ)).le
  have hψm : Measurable ψD :=
    hψ.continuous.measurable.comp ((measurable_id.sub_const c).const_smul D⁻¹)
  have hρvm : Measurable ρv := hρm.comp (measurable_reducePosition S)
  have hUm : Measurable U := combinedPotential_measurable M l hl g c
  have hψInt : Integrable ψD :=
    cutoff_integrable ψ c hD₀ hψ.continuous (fun x hx => (hSupp x hx).2)
  have hd : Measurable d := (twistDisplacement_continuous ℓ t hf.continuous).measurable
  refine compactTwist_average_le_of_centre_bound hD ht.le ht1 hP hQ f ψD ρv U
    (fun z hz => hoff z (le_of_not_gt fun h => hz (mem_ball_zero_iff.mpr h)))
    hψm hρvm hUm (fun x => hψ₀ _) hψInt hCψ hMass hd hMoving ?_
  exact fun ω a ha => hPoint ρ hρm hρ g hg a ha ω

set_option maxHeartbeats 1400000 in
/-- The contact estimate for the cut-off trial: the background charge times the weighted mass is at
most twice the charge-weighted contact at the nuclei of the ball of radius `3 * D`, plus errors of
order `t ^ (1 / 8) * D ^ 3` and `D ^ (14 / 5)`. -/
theorem cutoffTrial_averaged_contact {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys}
    (T : SurvivingTrace M c) {ψ : Phys → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψR : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hSupp : ∀ x, ψ x ≠ 0 → 1 / 2 < ‖x‖ ∧ ‖x‖ < 1)
    {f : Phys → ℝ} (hf : ContDiff ℝ 2 f)
    (hrad : ∀ x y : Phys, ‖x‖ = ‖y‖ → f x = f y)
    (hoff : ∀ z, 1 ≤ ‖z‖ → f z = 0)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ) (hRange : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1)
    (hOne : ∀ s ≤ 1, χ s = 1) (hOff : ∀ s, 2 ≤ s → χ s = 0)
    {Bχ : ℝ} (hχ' : ∀ s, |deriv χ s| ≤ Bχ)
    {G₁ : Cell → ℝ} (hG₁ : IsPeriodicGreen Λ G₁) (g₁ : GreenLocalRepresentative Λ G₁)
    {b r₀ Cw Cdensity Cvariation : ℝ} (hb : 0 < b) (hr₀ : 0 ≤ r₀) (hCw : 0 ≤ Cw)
    (hCdensity : 0 ≤ Cdensity) (hCvariation : 0 ≤ Cvariation) :
    ∃ K Ctrial Ccharge Cpot : ℝ, 0 < K ∧ 0 ≤ Ctrial ∧ 0 ≤ Ccharge ∧ 0 ≤ Cpot ∧
      ∀ t : ℝ, 0 < t → t ≤ T.a → t ≤ 1 → ∀ᶠ D : ℝ in atTop, ∀ᶠ j in atTop,
        let l := T.G.size j
        let hl := T.G.size_pos j
        let E := T.G.ensemble j
        let S := Λ.supercell l hl
        let n := spectators M l
        let w := FieldWeightedJets.normalizeColumn (oneHoleMaskedTrace E c (centreCharge M c) T.δ T.m (T.i j))
        let F := fun p : ColumnIndex n => restoredFieldEnergy E T.η T.a D c p.2.2
        let v := FieldWeightedJets.normalizeColumn (spectatorMul S n (fun p => χ (F p / (K * D ^ 3))) w)
        let ψD := fun x : Phys => ψ (D⁻¹ • (x - c))
        let ℓ := D ^ (4 / 5 : ℝ)
        let d := twistDisplacement ℓ t f
        (ENNReal.ofReal (1 / 2 : ℝ) ≤ ∫⁻ p in {p | F p ≤ K * D ^ 3}, ‖w p‖ₑ ^ 2
          ∂columnMeasure S n) ∧
        ∀ (ρ : Cell → ℝ), Measurable ρ → IsColumnDensity S v ρ →
        ∀ (g : GreenLocalRepresentative S E.cell.green), g.value = E.greenRep →
        ∀ (ρw : Phys → ℝ) {Ccut Cmass : ℝ}, 0 ≤ Ccut → 0 < Cmass →
        let ρv := fun x : Phys => ρ (reducePosition S x)
        let annulus := {x : Phys | D / 4 < ‖x - c‖ ∧ ‖x - c‖ < 3 * D / 2}
        b + t ≤ r₀ → b ≤ D → t ≤ D / 8 →
        2 * D ≤ (l : ℝ) * (greenInjectivityRadius Λ / 2) →
        (∀ᵐ x ∂(volume : Measure Phys), 0 ≤ ρv x) →
        IntegrableOn ρv (ball c (2 * D)) →
        (∫ x in ball c (2 * D), ρv x) ≤ Cdensity * D ^ (3 : ℕ) →
        Integrable (fun x => ψD x * ρv x) →
        let sites := nucleiBall M c (3 * D)
        let R := crystalNucleus M
        let Z := fun p : (_ : M.Site) × (Fin 3 → ℤ) => M.charge p.1
        (∀ i ∈ sites, ρw (R i) ≤ Cw) →
        (∀ i ∈ sites, ∀ᵐ x ∂(volume : Measure Phys), ‖x - R i‖ ≤ r₀ →
          ρv x ≤ 2 * ρw (R i) + Cvariation * ‖x - R i‖ ^ (1 / 8 : ℝ)) →
        (∀ᵐ z ∂(volume.restrict (ball (0 : Phys) 1)), ‖d z‖ ≤ t) →
        IntegrableOn (fun z => ‖d z‖ ^ 2) (ball (0 : Phys) 1) →
        (Cmass * t ^ 2 ≤ ∫ z in ball (0 : Phys) 1, ‖d z‖ ^ 2) →
        (∀ᵐ z ∂(volume.restrict (ball (0 : Phys) 1)), ∀ᵐ x ∂(volume : Measure Phys),
          ψD x * ρv x ≠ 0 → 0 < ‖d z‖ → IsRegularPoint M l hl c x ‖d z‖) →
        (∀ᵐ z ∂(volume.restrict (ball (0 : Phys) 1)), ∀ᵐ x ∂(volume : Measure Phys),
          ψD x * ρv x ≠ 0 → ‖x - c‖ + ‖d z‖ ≤ 3 * D) →
        (∀ᵐ z ∂(volume.restrict (ball (0 : Phys) 1)), ∀ᵐ ω ∂rotationHaar, ∀ x,
          |ψD (x - ℓ • rotationAction ω z) - ψD x| ≤ Ccut * (ℓ / D) ∧
          (x ∉ annulus → ψD (x - ℓ • rotationAction ω z) = ψD x)) →
        ((supercellCharge M l - 1) / S.vol) * (∫ x, ψD x * ρv x) ≤
          2 * (∑ i ∈ sites, Z i * ρw (R i)) + (Cvariation * Ccharge) * t ^ (1 / 8 : ℝ) * D ^ 3 +
          ((Ctrial + (volume : Measure Phys).real (ball 0 1) * (2 * Ccut * Cpot)) /
            ((2 * Real.pi / 3) * Cmass)) * t⁻¹ ^ 2 * D ^ (14 / 5 : ℝ) := by
  obtain ⟨K, Ctrial, hK, hCtrial, hTrial⟩ :=
    cutoffTrial_average_le T hψ (fun x => (hψR x).1) hSupp hf hrad hoff χ hχ hRange hOne hOff hχ'
  obtain ⟨Ccharge, hCcharge, Cpot, hCpot, hShifted⟩ :=
    averaged_contact_of_trial M hG₁ g₁ hb hr₀ hCw hCdensity hCvariation rotationHaar_orientationLaw
  refine ⟨K, Ctrial, Ccharge, Cpot, hK, hCtrial, hCcharge, hCpot, ?_⟩
  intro t ht htA ht1
  filter_upwards [hTrial t ht htA ht1, eventually_ge_atTop (1024 : ℝ)] with D hTrialD hDlarge
  have hD : 1 ≤ D := (by norm_num : (1 : ℝ) ≤ 1024).trans hDlarge
  filter_upwards [hTrialD] with j hj
  intro l hl E S n w F v ψD ℓ d
  obtain ⟨hGood, hTrialj⟩ := hj
  refine ⟨hGood, ?_⟩
  intro ρ hρm hρ g hg ρw Ccut Cmass hCcut hCmass ρv annulus hbt hbD htD hChart
    hρv hBall hMass hW sites R Z hTrace hComparison hd hMomentInt hMoment hRegular hSupport
    hCutoff
  obtain ⟨hMoving, hFrozen⟩ :=
    cutoffTrial_moving_held_integrable T j (D := D) (t := t) (K := K) hDlarge ht
      hψ hψR hSupp hf.continuous χ hG₁ g₁ hb hr₀ hCw hCdensity hCvariation
      ρ hρm hρ g ρw hbt hbD htD hChart hρv hBall hMass hTrace hComparison hd
  have hTrialExact := hTrialj ρ hρm hρ g hg hMoving
  have hρvm : Measurable ρv := hρm.comp (measurable_reducePosition S)
  exact hShifted l hl E.cell.green_eq g c d ψD ρv ρw
    (D := D) (t := t) (Ccut := Ccut) (Ctrial := Ctrial) (Cmass := Cmass)
    hD ht hCcut hCtrial hCmass hbt hbD htD hChart hρvm hρv (fun x => hψR _) hBall hMass hW
    hTrace hComparison hd hMomentInt hMoment hRegular hSupport hCutoff hMoving hFrozen hTrialExact

end ThermalCrystals.Ground.AveragedRotation
