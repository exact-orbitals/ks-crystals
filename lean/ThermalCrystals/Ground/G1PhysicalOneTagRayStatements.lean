import ThermalCrystals.Ground.G1PhysicalCollarStatements
import ThermalCrystals.Ground.G1EulerRemainderStatements
import ThermalCrystals.Ground.NormingPatchAmplitude

/-! # Field-weighted ray Taylor remainder of the physical one-tag increment -/

noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff

namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic SpectatorSymbol

/-- The log-radius remainder of the first-tag-only physical increment,
including order zero, is paid by the fixed observation-window field amplitude. -/
def g1_physical_oneTag_ray_remainder_budget_statement : Prop :=
  ∀ {b : ℝ} {κ : Phys → ℝ} (_hκ : GreenSmear b κ)
    (m N : ℕ), ∃ A : ℝ, 0 ≤ A ∧
    ∀ {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ},
    IsPeriodicGreen (Λ.supercell l hl) G →
    ∀ (g : GreenLocalRepresentative (Λ.supercell l hl) G) (η : NeutralSmear) {ρ : ℝ},
    GreenSmear ρ η.profile → b ≤ ρ → ∀ {n : ℕ}, M.q * l ^ 3 = n + 2 →
    ∀ (c R : Phys) (ζ o : ℝ) {a t D : ℝ}, 0 < t → ‖toCoordCLM Λ‖ * (t + ρ) < 2 * a →
    (∀ p, crystalNucleus M p = c ∨ D ≤ ‖c - crystalNucleus M p‖) → t + ρ ≤ D →
    max t ρ < greenInjectivityRadius (Λ.supercell l hl) →
    ∀ (p : ColumnIndex' n), p ∈ twoHoleSupport (greenProjection (Λ.supercell l hl) c)
      (greenProjection (Λ.supercell l hl) R) (a / (l : ℝ)) n →
    ∀ (u : Phys), ‖u‖ ≤ 1 → ∀ {r₀ T : ℝ}, 0 < r₀ → r₀ ≤ 1 →
    r₀ < T → T ≤ t → r₀ + b < t → r₀ + b ≤ o →
    let S := Λ.supercell l hl
    let X := greenProjection S c
    let q := p.2.2.2
    let F := patchAmplitude S G η (twoHoleRestoredIonic M l hl G η c (twoHoleSiteCharge M l hl X))
      (twoHoleRestoredIonic M l hl G η R ζ) (closedBall c o) (closedBall R o) (fun i => (q i).1)
    let f := fun s : ℝ => twoHoleOneTagIncrement M l hl g X (s • u) q
    ∀ j ≤ N, ∀ r ∈ Ioc (0 : ℝ) r₀,
      |iteratedDeriv j (fun s => f (Real.exp s) - g1RayTaylor m f (Real.exp s)) (Real.log r)| ≤
        ((N : ℝ) + 1) ^ j * (((m : ℝ) + 1) * (A * F)) * r ^ m

end ThermalCrystals.Ground
