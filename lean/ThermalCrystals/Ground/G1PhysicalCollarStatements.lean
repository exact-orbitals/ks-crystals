import ThermalCrystals.Ground.NormingTaylorKernel
import ThermalCrystals.Ground.TwoHoleFormLower
import ThermalCrystals.Ground.TwoHoleExteriorEnergy

/-! # Physical G1 clearance and translated regular-field tensor estimates -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology

namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic

/-- A signed radial-kernel tensor at a displaced first tag is paid by a fixed observation window. -/
def g1_norming_radial_tensor_budget_statement : Prop :=
  ∀ {P κ : Phys → ℝ}, ContDiff ℝ ∞ P → ∀ {r : ℝ}, GreenSmear r κ →
    ∀ (C : ℝ) (d : ℕ) (v : Fin (d + 1) → Phys) (x : Phys),
    (∀ᶠ y in 𝓝 x, (∫ t, P (y + t) ∂twoHoleRadialLaw κ) = P y - C) →
    ∀ (R : ℝ), ‖x‖ + r ≤ R →
    |iteratedFDeriv ℝ (d + 1) P x v| ≤
      Real.sqrt (∫ t in closedBall (0 : Phys) R, |fderiv ℝ P t (v (Fin.last d))| ^ 2) *
        Real.sqrt (∫ t in closedBall (0 : Phys) r, |iteratedFDeriv ℝ d κ (-t) (Fin.init v)| ^ 2)

/-- On the physical sharp support, the one-tag increment agrees on a cleared collar with a globally smooth regularized increment. -/
def g1_oneTag_eq_regular_on_support_statement : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ},
    IsPeriodicGreen (Λ.supercell l hl) G →
    ∀ (g : GreenLocalRepresentative (Λ.supercell l hl) G) (η : NeutralSmear) {ρ : ℝ},
    GreenSmear ρ η.profile → ∀ {n : ℕ}, M.q * l ^ 3 = n + 2 →
    ∀ (c R : Phys) {a t D : ℝ}, 0 < t → ‖toCoordCLM Λ‖ * (t + ρ) < 2 * a →
    (∀ p, crystalNucleus M p = c ∨ D ≤ ‖c - crystalNucleus M p‖) → t + ρ ≤ D →
    max t ρ < greenInjectivityRadius (Λ.supercell l hl) → ∀ (p : ColumnIndex' n),
    p ∈ twoHoleSupport (greenProjection (Λ.supercell l hl) c)
      (greenProjection (Λ.supercell l hl) R) (a / (l : ℝ)) n →
    let S := Λ.supercell l hl
    let X := greenProjection S c
    let q := p.2.2.2
    let P := normingRegularTag M l hl G η X (fun i => (q i).1)
    EqOn (fun x => twoHoleOneTagIncrement M l hl g X x q) (fun x => P x - P 0) (ball 0 t)

end ThermalCrystals.Ground
