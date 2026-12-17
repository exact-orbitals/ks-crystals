import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.Basic

/-! # Weak equations tested on joint chart functions and spectator form vectors -/

open Set
open scoped ContDiff
noncomputable section
namespace ThermalCrystals.Ground.ColumnEngine

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The two sides act on one joint smooth chart test and one spectator form vector. -/
def ProductWeakEquation (Ω : Set X) (D : H → Prop) (lhs rhs : (X → ℂ) → H → ℂ) : Prop :=
  ∀ (φ : X → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ v : H, D v → lhs φ v = rhs φ v

/-- The tensors available as energy tests in a common realization. -/
def productTestAtoms {V : Type*} (Ω : Set X) (D : H → Prop)
    (atom : (X → ℂ) → H → V) : Set V :=
  {w | ∃ (φ : X → ℂ), ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
    ∃ v, D v ∧ w = atom φ v}

end ThermalCrystals.Ground.ColumnEngine
