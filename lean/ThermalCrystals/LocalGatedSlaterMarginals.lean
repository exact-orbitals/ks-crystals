import ThermalCrystals.LocalWindowTrialDensity
import ThermalCrystals.LocalCanonicalSlaterPairs

/-! # Actual spatial marginals of the measurable gated determinant mixture -/
noncomputable section
open MeasureTheory Matrix Finset
namespace ThermalCrystals.BlobBudget
open CanonicalOccupations

def SlaterMarginals (S : Lattice) {d N : ℕ} (rows : Fin d → Cell → ℝ)
    (q : Finset (Fin d) → ℝ) (ρ : Cell → ℝ) : Prop :=
  ∃ (s : Fin d → ℝ) (P : PauliLaw s (N+2)),
    (∀ I, P.prob I=q I) ∧ (∀ j, Continuous (rows j)) ∧
    (∀ I, 0 < P.prob I → I.card=N+2 ∧ ∀ i j : I,
      (∫ θ, rows i θ*rows j θ ∂cellMeasure S) = if i=j then 1 else 0) ∧
    (∀ x, moment P.prob (fun I => occupiedDensity (cellMeasure S) rows (N+1) I x) = ρ x) ∧
    ∀ x y, moment P.prob (fun I => occupiedPair (cellMeasure S) rows N I x y) ≤ ρ x*ρ y

end ThermalCrystals.BlobBudget
