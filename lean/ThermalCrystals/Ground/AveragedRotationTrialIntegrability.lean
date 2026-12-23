module

public import ThermalCrystals.Ground.CutoffTrialDensity
public import ThermalCrystals.Ground.AveragedRotationIntegrability
public import ThermalCrystals.Ground.AveragedRotationWeights
public import ThermalCrystals.Ground.AveragedRotationShiftedContact
public import ThermalCrystals.Ground.SurvivingTrace

/-! # Integrability of the moving and the fixed weights for the trial -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set

namespace ThermalCrystals.Ground.AveragedRotation

open Interacting Transport

set_option maxHeartbeats 1400000 in
/-- The density bounds of the trial and the shifted annular estimate give integrability of the
increments with the moving and with the fixed weight. -/
theorem cutoffTrial_moving_held_integrable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys}
    (T : SurvivingTrace M c) (j : ℕ) {D t K : ℝ} (hDlarge : 1024 ≤ D) (ht : 0 < t)
    {ψ : Phys → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψR : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hSupp : ∀ x, ψ x ≠ 0 → 1 / 2 < ‖x‖ ∧ ‖x‖ < 1)
    {f : Phys → ℝ} (hf : Continuous f) (χ : ℝ → ℝ)
    {G₁ : Cell → ℝ} (hG₁ : IsPeriodicGreen Λ G₁) (g₁ : GreenLocalRepresentative Λ G₁)
    {b r₀ Cw Cdensity Cvariation : ℝ} (hb : 0 < b) (hr₀ : 0 ≤ r₀) (hCw : 0 ≤ Cw)
    (hCdensity : 0 ≤ Cdensity) (hCvariation : 0 ≤ Cvariation) :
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
    ∀ (ρ : Cell → ℝ), Measurable ρ → IsColumnDensity S v ρ →
    ∀ (g : GreenLocalRepresentative S E.cell.green) (ρw : Phys → ℝ),
    let ρv := fun x : Phys => ρ (reducePosition S x)
    let U := heldPotential M l hl g.value c
    b + t ≤ r₀ → b ≤ D → t ≤ D / 8 →
    2 * D ≤ (l : ℝ) * (greenInjectivityRadius Λ / 2) →
    (∀ᵐ x ∂(volume : Measure Phys), 0 ≤ ρv x) →
    IntegrableOn ρv (ball c (2 * D)) →
    (∫ x in ball c (2 * D), ρv x) ≤ Cdensity * D ^ 3 →
    (∀ i ∈ nucleiBall M c (3 * D), ρw (crystalNucleus M i) ≤ Cw) →
    (∀ i ∈ nucleiBall M c (3 * D), ∀ᵐ x ∂(volume : Measure Phys),
      ‖x - crystalNucleus M i‖ ≤ r₀ →
      ρv x ≤ 2 * ρw (crystalNucleus M i) + Cvariation * ‖x - crystalNucleus M i‖ ^ (1 / 8 : ℝ)) →
    (∀ᵐ z ∂(volume.restrict (ball (0 : Phys) 1)), ‖d z‖ ≤ t) →
    Integrable (fun p : Phys × (RotationGroup × Phys) =>
      (ψD (p.2.2 - ℓ • rotationAction p.2.1 p.1) * ρv p.2.2) *
        rotationIncrement U (rotationAction p.2.1 (d p.1)) p.2.2)
      ((volume.restrict (ball (0 : Phys) 1)).prod (rotationHaar.prod volume)) ∧
    Integrable (fun p : Phys × (RotationGroup × Phys) =>
      (ψD p.2.2 * ρv p.2.2) * rotationIncrement U (rotationAction p.2.1 (d p.1)) p.2.2)
      ((volume.restrict (ball (0 : Phys) 1)).prod (rotationHaar.prod volume)) := by
  intro l hl E S n w F v ψD ℓ d ρ hρm _hDensity g ρw ρv U
    hbt hbD htD hChart hρv hBall hMass hTrace hComparison hd
  have hD : 1 ≤ D := (by norm_num : (1 : ℝ) ≤ 1024).trans hDlarge
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  let annulus := {x : Phys | D / 4 < ‖x - c‖ ∧ ‖x - c‖ < 3 * D / 2}
  have hρvm : Measurable ρv := hρm.comp (measurable_reducePosition S)
  have hUm : Measurable U := combinedPotential_measurable M l hl g c
  obtain ⟨hψm, hRange, hOutside, _, _, hCutoff⟩ :=
    scaledCutoff_properties c hD₀ (scaledCutoff_scale_le_quarter hDlarge) ψ hψ hψR hSupp
  obtain ⟨hShiftMeas, hDispMeas⟩ := rotationHaar_rotated_maps_measurable ℓ t hf
  obtain ⟨hmass, hmassBound⟩ :=
    annular_density_mass_of_ball c (D := D) (Cdensity := Cdensity) ρv hρv hBall hMass
  obtain ⟨_, hNear⟩ := nuclear_density_caps_of_trial_comparison M c hb.le hbt hCvariation
    ρv ρw hTrace hComparison
  have hCnear : 0 ≤ 2 * Cw + Cvariation * r₀ ^ (1 / 8 : ℝ) := by positivity
  obtain ⟨Ccharge, hCcharge, hCharge⟩ := nucleiBall_charge_le_cubic M
  obtain ⟨Cpot, _, hAnnulus⟩ :=
    combinedPotential_shiftedAnnulus_integral M hG₁ g₁ hb hCnear hCdensity hCcharge
  have hShiftBound := hAnnulus l hl E.cell.green_eq g c (D := D) (t := t)
    hD hbD htD hChart ρv hρvm hρv hmass hmassBound (hCharge c D hD) hNear
  have hOutsideShift :
      ∀ᵐ z ∂(volume.restrict (ball (0 : Phys) 1)), ∀ᵐ ω ∂rotationHaar, ∀ x ∉ annulus,
        ψD (x - ℓ • rotationAction ω z) = ψD x :=
    hCutoff.mono fun _ hz => hz.mono fun _ hw x hx => (hw x).2 hx
  have hAnn : ∀ᵐ z ∂(volume.restrict (ball (0 : Phys) 1)), ∀ᵐ ω ∂rotationHaar,
      Integrable (annulus.indicator fun x => ρv x * |U x|) ∧
      Integrable (annulus.indicator fun x => ρv x * |U (x + rotationAction ω (d z))|) ∧
      (∫ x, annulus.indicator (fun x => ρv x * |U x|) x) ≤ Cpot * D ^ 3 ∧
      (∫ x, annulus.indicator (fun x => ρv x * |U (x + rotationAction ω (d z))|) x) ≤ Cpot * D ^ 3 := by
    have hZero := hShiftBound 0 (by simpa using ht.le)
    simp only [add_zero] at hZero
    filter_upwards [hd] with z hz
    exact ae_of_all _ fun ω => by
      have hNorm : ‖rotationAction ω (d z)‖ ≤ t := by
        rw [(rotationAction ω).norm_map]
        exact hz
      have hShift := hShiftBound (rotationAction ω (d z)) hNorm
      exact ⟨hZero.1, hShift.1, hZero.2, hShift.2⟩
  exact moving_held_integrable_of_annulus rotationHaar ψD ρv U
    (fun z ω => ℓ • rotationAction ω z) (fun z ω => rotationAction ω (d z)) annulus
    hψm hρvm hUm hShiftMeas hDispMeas hRange hOutside hρv hOutsideShift hAnn

end ThermalCrystals.Ground.AveragedRotation
