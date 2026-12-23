module

public import ThermalCrystals.Ground.AveragedRotationContactChart
public import ThermalCrystals.Ground.AveragedRotationAnnulusBounds

/-! # Contact estimate with the annular potential bound -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators

namespace ThermalCrystals.Ground.AveragedRotation

open Interacting Transport

set_option maxHeartbeats 800000 in
/-- The contact estimate from the averaged energy bound and the mass and nuclear bounds of the
trial density. The potential is bounded on the shifted annulus by the Coulomb majorant. -/
theorem averaged_contact_of_trial
    {Λ : Lattice} (M : NeutralMotif Λ)
    {G₁ : Cell → ℝ} (hG₁ : IsPeriodicGreen Λ G₁) (g₁ : GreenLocalRepresentative Λ G₁)
    {b r₀ Cw Cdensity Cvariation : ℝ} (hb : 0 < b) (hr₀ : 0 ≤ r₀) (hCw : 0 ≤ Cw)
    (hCdensity : 0 ≤ Cdensity) (hCvariation : 0 ≤ Cvariation)
    {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
    {Ω : A → Phys ≃ₗᵢ[ℝ] Phys} (hΩ : OrientationLaw μ Ω) :
    ∃ Ccharge ≥ (0 : ℝ), ∃ Cpot ≥ (0 : ℝ),
    ∀ (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    (g : GreenLocalRepresentative (Λ.supercell l hl) G)
    (c : Phys) (d : Phys → Phys) (ψ ρv ρw : Phys → ℝ)
    {D t Ccut Ctrial Cmass : ℝ}
    (hD : 1 ≤ D) (ht : 0 < t) (hCcut : 0 ≤ Ccut)
    (hCtrial : 0 ≤ Ctrial) (hCmass : 0 < Cmass)
    (hbt : b + t ≤ r₀) (hbD : b ≤ D) (htD : t ≤ D / 8)
    (hChart : 2 * D ≤ (l : ℝ) * (greenInjectivityRadius Λ / 2))
    (hρvm : Measurable ρv)
    (hρv : ∀ᵐ x ∂(volume : Measure Phys), 0 ≤ ρv x)
    (hψRange : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hBall : IntegrableOn ρv (ball c (2 * D)))
    (hMass : (∫ x in ball c (2 * D), ρv x ∂(volume : Measure Phys)) ≤
      Cdensity * D ^ (3 : ℕ))
    (hW : Integrable (fun x => ψ x * ρv x)),
    let sites := nucleiBall M c (3 * D)
      let R := crystalNucleus M
      let Z := fun p : (_ : M.Site) × (Fin 3 → ℤ) => M.charge p.1
    ∀ (hTrace : ∀ i ∈ sites, ρw (R i) ≤ Cw)
    (hComparison : ∀ i ∈ sites, ∀ᵐ x ∂(volume : Measure Phys),
      ‖x - R i‖ ≤ r₀ →
        ρv x ≤ 2 * ρw (R i) + Cvariation * ‖x - R i‖ ^ (1 / 8 : ℝ))
    (hd : ∀ᵐ z ∂(volume.restrict (ball (0 : Phys) 1)), ‖d z‖ ≤ t)
    (hMomentInt : IntegrableOn (fun z => ‖d z‖ ^ 2) (ball (0 : Phys) 1))
    (hMoment : Cmass * t ^ 2 ≤ ∫ z in ball (0 : Phys) 1, ‖d z‖ ^ 2)
    (hRegular : ∀ᵐ z ∂(volume.restrict (ball (0 : Phys) 1)),
      ∀ᵐ x ∂(volume : Measure Phys), ψ x * ρv x ≠ 0 →
        0 < ‖d z‖ → IsRegularPoint M l hl c x ‖d z‖)
    (hSupport : ∀ᵐ z ∂(volume.restrict (ball (0 : Phys) 1)),
      ∀ᵐ x ∂(volume : Measure Phys), ψ x * ρv x ≠ 0 → ‖x - c‖ + ‖d z‖ ≤ 3 * D),
    let ℓ := D ^ (4 / 5 : ℝ)
    let U := heldPotential M l hl g.value c
    let annulus := {x : Phys | D / 4 < ‖x - c‖ ∧ ‖x - c‖ < 3 * D / 2}
    ∀ (hCutoff : ∀ᵐ z ∂(volume.restrict (ball (0 : Phys) 1)), ∀ᵐ ω ∂μ, ∀ x,
      |ψ (x - ℓ • Ω ω z) - ψ x| ≤ Ccut * (ℓ / D) ∧
        (x ∉ annulus → ψ (x - ℓ • Ω ω z) = ψ x))
    (hMoving : Integrable
      (fun p : Phys × (A × Phys) =>
        (ψ (p.2.2 - ℓ • Ω p.2.1 p.1) * ρv p.2.2) *
          rotationIncrement U (Ω p.2.1 (d p.1)) p.2.2)
      ((volume.restrict (ball (0 : Phys) 1)).prod (μ.prod volume)))
    (hFrozen : Integrable
      (fun p : Phys × (A × Phys) =>
        (ψ p.2.2 * ρv p.2.2) * rotationIncrement U (Ω p.2.1 (d p.1)) p.2.2)
      ((volume.restrict (ball (0 : Phys) 1)).prod (μ.prod volume)))
    (hTrial : (∫ z in ball (0 : Phys) 1,
      ∫ ω, (∫ x, (ψ (x - ℓ • Ω ω z) * ρv x) * rotationIncrement U (Ω ω (d z)) x) ∂μ) ≤
        Ctrial * D ^ (14 / 5 : ℝ)),
    ((supercellCharge M l - 1) / (Λ.supercell l hl).vol) * (∫ x, ψ x * ρv x) ≤
      2 * (∑ i ∈ sites, Z i * ρw (R i)) + (Cvariation * Ccharge) * t ^ (1 / 8 : ℝ) * D ^ 3 +
      ((Ctrial + (volume : Measure Phys).real (ball 0 1) * (2 * Ccut * Cpot)) /
        ((2 * Real.pi / 3) * Cmass)) * t⁻¹ ^ 2 * D ^ (14 / 5 : ℝ) := by
  let Cnear := 2 * Cw + Cvariation * r₀ ^ (1 / 8 : ℝ)
  have hCnear : 0 ≤ Cnear := by dsimp [Cnear]; positivity
  obtain ⟨Ccharge, hCcharge, hcharge⟩ := nucleiBall_charge_le_cubic M
  obtain ⟨Cpot, hCpot, hann⟩ := combinedPotential_shiftedAnnulus_integral M hG₁ g₁
    hb hCnear hCdensity hCcharge
  refine ⟨Ccharge, hCcharge, Cpot, hCpot, ?_⟩
  intro l hl G hG g c d ψ ρv ρw D t Ccut Ctrial Cmass hD ht hCcut hCtrial hCmass
    hbt hbD htD hChart hρvm hρv hψRange hBall hMass hW
    sites R Z hTrace hComparison hd hMomentInt hMoment hRegular hSupport
    ℓ U annulus hCutoff hMoving hFrozen hTrial
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  obtain ⟨hmass, hmassBound⟩ := annular_density_mass_of_ball c (D := D) (Cdensity := Cdensity) ρv hρv hBall hMass
  obtain ⟨hContact, hNear⟩ :=
    nuclear_density_caps_of_trial_comparison M c hb.le hbt hCvariation ρv ρw hTrace hComparison
  have hCharge := hcharge c D hD
  have hAnnulus :=
    hann l hl hG g c (D := D) (t := t) hD hbD htD hChart ρv hρvm hρv hmass hmassBound
      hCharge hNear
  exact averaged_contact_of_held_orientation M l hl hG g hΩ c d ψ ρv ρw
    (D := D) (t := t) (Ccut := Ccut) (Cpot := Cpot) (Ctrial := Ctrial)
    (Cvariation := Cvariation) (Cmass := Cmass) (Ccharge := Ccharge)
    hD₀ ht hCcut hCpot hCtrial hCvariation hCmass hρv hψRange hW
    hContact hCharge hd hMomentInt hMoment hRegular hSupport hCutoff hAnnulus hMoving hFrozen hTrial

end ThermalCrystals.Ground.AveragedRotation
