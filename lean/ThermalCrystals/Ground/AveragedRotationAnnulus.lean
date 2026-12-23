module

public import ThermalCrystals.Ground.AveragedRotationPotentialMajorant
public import ThermalCrystals.Ground.AveragedRotationPotential

/-! # Shifted annular integrals of the combined potential

The combined potential, integrated over an annulus against a density and evaluated at a shifted
point. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators

namespace ThermalCrystals.Ground.AveragedRotation

open Interacting Transport

/-- The integral of `ρv x * |U (x + s)|` over the annulus is at most `Cpot * D ^ 3`, uniformly in
the shift `s` of length at most `t`. The inputs are the mass of the density in the annulus, its
bound near the nuclei and the total nuclear charge in a ball of radius `3 * D`. -/
theorem combinedPotential_shiftedAnnulus_integral {Λ : Lattice} (M : NeutralMotif Λ)
    {G₁ : Cell → ℝ} (hG₁ : IsPeriodicGreen Λ G₁) (g₁ : GreenLocalRepresentative Λ G₁)
    {b Cnear Cmass Ccharge : ℝ} (hb : 0 < b)
    (hCnear : 0 ≤ Cnear) (hCmass : 0 ≤ Cmass) (hCcharge : 0 ≤ Ccharge) :
    ∃ Cpot ≥ (0 : ℝ), ∀ (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ},
      IsPeriodicGreen (Λ.supercell l hl) G →
      ∀ (g : GreenLocalRepresentative (Λ.supercell l hl) G) (c : Phys) {D t : ℝ},
      1 ≤ D → b ≤ D → t ≤ D / 8 → 2 * D ≤ (l : ℝ) * (greenInjectivityRadius Λ / 2) →
      let annulus := {x : Phys | D / 4 < ‖x - c‖ ∧ ‖x - c‖ < 3 * D / 2}
      let sites := nucleiBall M c (3 * D)
      let U := fun y : Phys =>
        nuclearPotential M l hl g.value (reducePosition (Λ.supercell l hl) y) -
          g.value (reducePosition (Λ.supercell l hl) y - reducePosition (Λ.supercell l hl) c)
      ∀ (ρ : Phys → ℝ), Measurable ρ → (∀ᵐ x ∂(volume : Measure Phys), 0 ≤ ρ x) →
        Integrable (annulus.indicator ρ) →
        (∫ x, annulus.indicator ρ x) ≤ Cmass * D ^ 3 →
        (∑ p ∈ sites, M.charge p.1) ≤ Ccharge * D ^ 3 →
        (∀ p ∈ sites, ∀ᵐ x ∂(volume : Measure Phys),
          ‖x - crystalNucleus M p‖ ≤ b + t → ρ x ≤ Cnear) →
        ∀ v : Phys, ‖v‖ ≤ t →
          Integrable (annulus.indicator fun x => ρ x * |U (x + v)|) ∧
          (∫ x, annulus.indicator (fun x => ρ x * |U (x + v)|) x) ≤ Cpot * D ^ 3 := by
  obtain ⟨B, hB, hmajor⟩ := combinedPotential_shiftedAnnulus_majorant M hG₁ g₁ hb
  refine ⟨B * Cmass + (2 * Cnear * (2 * Real.pi / 3) * (2 * b)^2) * Ccharge,
    by positivity, ?_⟩
  intro l hl G hG g c D t hD hbD ht hchart annulus sites U
    ρ hρm hρ hmass hmassBound hchargeBound hnear v hv
  have hAnn : MeasurableSet annulus := by
    exact (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).measurableSet.inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).measurableSet
  have hbound : ∀ᵐ x ∂(volume : Measure Phys), x ∈ annulus → |U (x + v)| ≤ B +
      ∑ p ∈ sites, M.charge p.1 *
        (if ‖x + v - crystalNucleus M p‖ ≤ b then ‖x + v - crystalNucleus M p‖⁻¹ else 0) := by
    filter_upwards [hmajor l hl hG g c hD hbD hchart v (hv.trans ht)] with x hx ha
    exact hx ha.1 ha.2
  exact annular_shiftedPotential_le sites (crystalNucleus M) (fun p => M.charge p.1)
    hAnn U ρ (combinedPotential_measurable M l hl g c) hρm hρ hb hB hCnear
    (fun p _ => (M.charge_pos p.1).le) hmass hmassBound hchargeBound hnear v hv hbound

end ThermalCrystals.Ground.AveragedRotation
