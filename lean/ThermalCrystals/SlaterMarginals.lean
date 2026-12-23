module

public import ThermalCrystals.LocalWindowTrialDensity
public import ThermalCrystals.LocalCanonicalSlaterPairs

/-! The condition on a mixture of determinants that its density is `ρ` and its pair density is at
most the product of the densities. -/

@[expose] public noncomputable section
open MeasureTheory Matrix Finset
namespace ThermalCrystals.Crowding
open CanonicalOccupations

/-- The probabilities `q` on sets of `N + 2` orbitals define a mixture of determinants of
orthonormal continuous orbitals, with density `ρ` and pair density at most `ρ(x) ρ(y)`. -/
def SlaterMarginals (S : Lattice) {d N : ℕ} (rows : Fin d → Cell → ℝ)
    (q : Finset (Fin d) → ℝ) (ρ : Cell → ℝ) : Prop :=
  ∃ (s : Fin d → ℝ) (P : PauliLaw s (N+2)),
    (∀ I, P.prob I=q I) ∧ (∀ j, Continuous (rows j)) ∧
    (∀ I, 0 < P.prob I → I.card=N+2 ∧ ∀ i j : I,
      (∫ θ, rows i θ*rows j θ ∂cellMeasure S) = if i=j then 1 else 0) ∧
    (∀ x, moment P.prob (fun I => occupiedDensity (cellMeasure S) rows (N+1) I x) = ρ x) ∧
    ∀ x y, moment P.prob (fun I => occupiedPair (cellMeasure S) rows N I x y) ≤ ρ x*ρ y

end ThermalCrystals.Crowding
