import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # Fixed-window L² bounds for translated signed Coulomb field averages -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

universe u

namespace ThermalCrystals.Ground

/-- A signed kernel stays on its fixed support while the field is sampled on a
translated subset of the observation patch. The bound keeps the kernel's L² norm
fixed and uses the field energy on the entire observation patch. -/
def g1_signed_field_average_statement : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) (e : X ≃ᵐ X),
    MeasurePreserving e μ μ → ∀ (S O : Set X), e '' S ⊆ O →
    ∀ (F w : X → ℝ), MemLp F 2 (μ.restrict O) → MemLp w 2 (μ.restrict S) →
      |∫ x in S, F (e x) * w x ∂μ| ≤
        Real.sqrt (∫ x in O, |F x| ^ 2 ∂μ) * Real.sqrt (∫ x in S, |w x| ^ 2 ∂μ)

/-- The origin tensor identity exported by the radial reproduction kernel. Its
input is a locally valid mean formula up to an additive constant. -/
def G1OriginTensorFormula {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] (μ ν : Measure X) (S : Set X) (d : ℕ) (v : Fin (d + 1) → X)
    (w : X → ℝ) : Prop :=
  ∀ (P : X → ℝ) (C : ℝ), ContDiff ℝ ∞ P →
    (∀ᶠ y in 𝓝 (0 : X), (∫ t, P (y + t) ∂ν) = P y - C) →
    iteratedFDeriv ℝ (d + 1) P 0 v =
      ∫ t in S, fderiv ℝ P t (v (Fin.last d)) * w t ∂μ

/-- The same origin kernel bounds the tensor at any cleared evaluation point.
The gradient is sampled in a moving window contained in the fixed observation
patch. The potential itself is not re-anchored at a new nucleus. -/
def g1_offCentre_tensor_budget_statement : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
    (μ ν : Measure X) (S O : Set X) (d : ℕ) (v : Fin (d + 1) → X) (w : X → ℝ),
    G1OriginTensorFormula μ ν S d v w →
    ∀ (P : X → ℝ) (C : ℝ), ContDiff ℝ ∞ P →
    ∀ (x : X), (∀ᶠ y in 𝓝 x, (∫ t, P (y + t) ∂ν) = P y - C) →
    ∀ (e : X ≃ᵐ X), MeasurePreserving e μ μ → (∀ t, e t = x + t) → e '' S ⊆ O →
      MemLp (fun t => fderiv ℝ P t (v (Fin.last d))) 2 (μ.restrict O) →
      MemLp w 2 (μ.restrict S) →
      |iteratedFDeriv ℝ (d + 1) P x v| ≤
        Real.sqrt (∫ t in O, |fderiv ℝ P t (v (Fin.last d))| ^ 2 ∂μ) *
          Real.sqrt (∫ t in S, |w t| ^ 2 ∂μ)

end ThermalCrystals.Ground
