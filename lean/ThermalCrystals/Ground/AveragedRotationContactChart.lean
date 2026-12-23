module

public import ThermalCrystals.Ground.AveragedRotationFreeze
public import ThermalCrystals.Ground.AveragedRotationNuclearSum

/-! # Contact from averaged rotations in a chart

The spherical mean over the rotations bounds the contact at the nuclei from below. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators

namespace ThermalCrystals.Ground.AveragedRotation

open Interacting Transport

set_option maxHeartbeats 800000 in
/-- The background charge times the weighted mass is at most twice the weighted contact at the
nuclei, plus an error `t ^ (1 / 8) * D ^ 3` from the modulus of the density and an error
`D ^ (14 / 5)` from the energy comparison and from fixing the weight. The hypotheses are the
averaged energy bound, the annular potential bound, the geometry of the chart and the second moment
of the displacement. -/
theorem averaged_contact_of_held_orientation
    {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    (g : GreenLocalRepresentative (Λ.supercell l hl) G)
    {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
    {Ω : A → Phys ≃ₗᵢ[ℝ] Phys} (hΩ : OrientationLaw μ Ω)
    (c : Phys) (d : Phys → Phys) (ψ ρv : Phys → ℝ)
    (ρw : Phys → ℝ)
    {D t Ccut Cpot Ctrial Cvariation Cmass Ccharge : ℝ}
    (hD : 0 < D) (ht : 0 < t) (hCcut : 0 ≤ Ccut) (hCpot : 0 ≤ Cpot)
    (hCtrial : 0 ≤ Ctrial) (hCvariation : 0 ≤ Cvariation) (hCmass : 0 < Cmass)
    (hρv : ∀ᵐ x ∂(volume : Measure Phys), 0 ≤ ρv x)
    (hψRange : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hW : Integrable (fun x => ψ x * ρv x))
    : let sites := nucleiBall M c (3 * D)
      let R := crystalNucleus M
      let Z := fun p : (_ : M.Site) × (Fin 3 → ℤ) => M.charge p.1
      ∀ (hContact : ∀ i ∈ sites, ∀ᵐ x ∂(volume : Measure Phys),
      ‖x - R i‖ ≤ t → ρv x ≤ 2 * ρw (R i) + Cvariation * t ^ (1 / 8 : ℝ))
    (hCharge : (∑ i ∈ sites, Z i) ≤ Ccharge * D ^ 3)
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
    (hAnnulus : ∀ v : Phys, ‖v‖ ≤ t →
      Integrable (annulus.indicator fun x => ρv x * |U (x + v)|) ∧
        (∫ x, annulus.indicator (fun x => ρv x * |U (x + v)|) x) ≤ Cpot * D ^ 3)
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
  intro sites R Z hContact hCharge hd hMomentInt hMoment hRegular hSupport
    ℓ U annulus hCutoff hAnnulus hMoving hFrozen hTrial
  let ν := volume.restrict (ball (0 : Phys) 1)
  have hann : ∀ᵐ z ∂ν, ∀ᵐ ω ∂μ,
      Integrable (annulus.indicator fun x => ρv x * |U x|) ∧
        Integrable (annulus.indicator fun x => ρv x * |U (x + Ω ω (d z))|) ∧
      (∫ x, annulus.indicator (fun x => ρv x * |U x|) x) ≤ Cpot * D ^ 3 ∧
      (∫ x, annulus.indicator (fun x => ρv x * |U (x + Ω ω (d z))|) x) ≤ Cpot * D ^ 3 := by
    have hzero := hAnnulus 0 (by simpa using ht.le)
    simp only [add_zero] at hzero
    filter_upwards [hd] with z hz
    exact ae_of_all _ fun ω => by
      have hv := hAnnulus (Ω ω (d z)) (by simpa using hz)
      exact ⟨hzero.1, hv.1, hzero.2, hv.2⟩
  have hδ : 0 ≤ Ccut * (ℓ / D) := by dsimp [ℓ]; positivity
  obtain ⟨hInt, hUpper⟩ :=
    held_average_le μ ψ ρv U (fun z ω => ℓ • Ω ω z) (fun z ω => Ω ω (d z)) annulus
      hδ hρv hCutoff hann hMoving hFrozen hTrial
  have hScale : ℓ / D * D ^ 3 = D ^ (14 / 5 : ℝ) := by
    dsimp [ℓ]
    calc
      _ = D ^ (4 / 5 : ℝ) / D ^ (1 : ℝ) * D ^ (3 : ℝ) := by
        simp only [Real.rpow_one, Real.rpow_ofNat]
      _ = _ := by
        rw [← Real.rpow_sub hD, ← Real.rpow_add hD]
        norm_num
  have hUpper' := hUpper.trans_eq (show
      Ctrial * D ^ (14 / 5 : ℝ) +
        (volume : Measure Phys).real (ball 0 1) * (2 * (Ccut * (ℓ / D)) * (Cpot * D ^ 3)) =
      (Ctrial + (volume : Measure Phys).real (ball 0 1) * (2 * Ccut * Cpot)) * D ^ (14 / 5 : ℝ) by
    rw [← hScale]
    ring)
  have hcap i (hi : i ∈ sites) : ∀ᵐ x ∂(volume : Measure Phys), ‖x - R i‖ ≤ t →
      ψ x * ρv x ≤ 2 * ρw (R i) + Cvariation * t ^ (1 / 8 : ℝ) := by
    filter_upwards [hρv, hContact i hi] with x hx hR hxt
    exact (mul_le_of_le_one_left hx (hψRange x).2).trans (hR hxt)
  have hm : ∀ᵐ z ∂ν, ∀ᵐ x ∂(volume : Measure Phys), ψ x * ρv x ≠ 0 →
      (∫ ω, rotationIncrement U (Ω ω (d z)) x ∂μ) =
        (2 * Real.pi / 3) * ((supercellCharge M l - 1) / (Λ.supercell l hl).vol) * ‖d z‖ ^ 2 -
          ∑ i ∈ sites, Z i * rotationContactKernel ‖d z‖ (x - R i) := by
    filter_upwards [hRegular, hSupport] with z hz hp
    filter_upwards [hz, hp] with x hx hpx hWnonzero
    have h := (orientation_mean_increment M l hl hG g hΩ c x (d z) (hx hWnonzero)).2
    rw [nuclearContactKernels_eq_nucleiBall M l hl (norm_nonneg (d z)) c x (hpx hWnonzero)] at h
    exact h
  exact averaged_contact_le sites R Z (ρw ∘ R) (fun x => ψ x * ρv x) (fun z => ‖d z‖)
    (fun z x => ∫ ω, rotationIncrement U (Ω ω (d z)) x ∂μ)
    ht hD.le hCvariation (by positivity) hCmass hW
    (hρv.mono fun x hx => mul_nonneg (hψRange x).1 hx)
    (hd.mono fun z hz => ⟨norm_nonneg _, hz⟩) (fun i _ => (M.charge_pos i.1).le) hcap hm hMomentInt hMoment hCharge hInt hUpper'

end ThermalCrystals.Ground.AveragedRotation
