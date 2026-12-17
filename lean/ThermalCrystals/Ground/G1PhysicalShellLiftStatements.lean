import ThermalCrystals.Ground.LiftedSourceShell

/-! # G1 shell lift on the physical product chart -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

universe u

namespace ThermalCrystals.Ground

/-- The closed normalized annulus. The two boundary spheres are null in positive
Euclidean dimension, so the T2 open annulus gives the same restricted measure. -/
def g1ClosedShell {X : Type*} [Norm X] (t : ℝ) : Set X :=
  {x | t / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * t}

/-- The signed, normalized degree lift with the first-tag gauge and a radial and
transverse cutoff. For cutoffs equal to one, applying this to `B h` is the frozen
physical source formula. For derivative rows this operator does not differentiate the cutoffs. -/
def g1CutoffLift {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (k : ℕ) (a : Fin (2 * k + 1)) (κ : ℝ) (ξ : ℝ → ℝ) (χ : Phys → ℝ)
    (f : Phys × Phys → H) (z : PartialWaveSpace k × Phys) : H :=
  (-(ξ ‖z.1‖ * Real.exp (κ * ‖z.1‖)) * χ z.2) •
    (‖z.1‖⁻¹ ^ k • angCoeff ⟨k, a⟩ (fun x => f (x, z.2)) ‖z.1‖)

/-- Shell transfer used by G1. A normalized physical product-shell rate `k+α`
becomes the lifted rate `α`. The radius, harmonic and charge bounds precede all
column spaces and physical rows. In the G1 application `α = -ε`. -/
def g1_physical_shell_lift_statement : Prop :=
  ∀ (k : ℕ) (R Mκ : ℝ), 0 < R → 0 ≤ Mκ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (a : Fin (2 * k + 1)) (κ : ℝ), |κ| ≤ Mκ →
    ∀ (ξ : ℝ → ℝ) (χ : Phys → ℝ), Measurable ξ → Measurable χ →
      (∀ r, |ξ r| ≤ 1) → (∀ y, |χ y| ≤ 1) →
    ∀ (Y : Set Phys), MeasurableSet Y → ∀ (f : Phys × Phys → H), StronglyMeasurable f →
    ∀ (t B α : ℝ), 0 < t → t ≤ R / 2 → 0 ≤ B →
      let A : Set (Phys × Phys) := {x : Phys | t / 2 < ‖x‖ ∧ ‖x‖ < 2 * t} ×ˢ Y
      let L : Set (PartialWaveSpace k × Phys) := g1ClosedShell t ×ˢ Y
      MemLp f 2 (volume.restrict A) →
      t ^ (-(3 : ℝ)) * (∫ z in A, ‖f z‖ ^ 2) ≤ (B * t ^ ((k : ℝ) + α)) ^ 2 →
      MemLp (g1CutoffLift k a κ ξ χ f) 2 (volume.restrict L) ∧
      t ^ (-(2 * (k : ℝ) + 3)) * (∫ z in L, ‖g1CutoffLift k a κ ξ χ f z‖ ^ 2) ≤
        (C * B * t ^ α) ^ 2

end ThermalCrystals.Ground
