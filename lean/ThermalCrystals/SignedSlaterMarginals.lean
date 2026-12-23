module

public import ThermalCrystals.LocalSlaterPairEnergy
public import ThermalCrystals.GreenOffPole
public import ThermalCrystals.EuclideanWeyl

/-! The condition on a mixture of determinants that its density is `ρ`, that its pair density is
at most the product of the densities, and that its interaction energy is at most that of `ρ` plus
a constant for each electron. -/

@[expose] public noncomputable section
open MeasureTheory Set Finset
namespace ThermalCrystals.Crowding
open CanonicalOccupations

/-- A mixture of determinants with density `ρ`, pair density at most `ρ(x) ρ(y)`, and interaction
energy for `G` at most that of `ρ` plus `floorCost (n + 2) / 2`. -/
def SignedSlaterMarginals {n d : ℕ} (S : Lattice) (G : Cell → ℝ) (floorCost : ℝ)
    (rows : Fin d → Cell → ℝ) (prob : Finset (Fin d) → ℝ) (ρ : Cell → ℝ) : Prop :=
  let μ := cellMeasure S
  SlaterMarginals (N:=n) S rows prob ρ ∧
    (∫ z : Cell × Cell, G (z.1-z.2)*moment prob (fun I => occupiedPair μ rows n I z.1 z.2)
      ∂μ.prod μ)/2 ≤ (∫ z : Cell × Cell, G (z.1-z.2)*(ρ z.1*ρ z.2) ∂μ.prod μ)/2 + floorCost*(n+2:ℝ)/2

end ThermalCrystals.Crowding
