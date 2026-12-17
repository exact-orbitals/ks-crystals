import ThermalCrystals.LocalWindowTrialDensity
import ThermalCrystals.LocalCanonicalSlaterPairs

/-! # Directional kinetic contraction for a canonical occupation mask -/
noncomputable section
open Finset Matrix
namespace ThermalCrystals.BlobBudget
open CanonicalOccupations

/-- A single Gram rotation and its canonical fixed-cardinality mask law.
The rows and probabilities are arguments so other readouts can use the
same selected orbitals. -/
def GramMaskRotation {d : ℕ} (q : ℕ) (raw rows : Fin d → Cell → ℝ)
    (p : Finset (Fin d) → ℝ) : Prop :=
  ∃ (Q : Matrix (Fin d) (Fin d) ℝ) (s : Fin d → ℝ) (P : PauliLaw s q),
    Q*Qᵀ=1 ∧ (∀ I, P.prob I=p I) ∧
    ∀ j θ, rows j θ=(Real.sqrt (s j))⁻¹ * ∑ i, Q i j * raw i θ

end ThermalCrystals.BlobBudget
