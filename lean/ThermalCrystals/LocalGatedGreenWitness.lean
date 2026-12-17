import ThermalCrystals.LocalGatedGreenPairEnergy
import ThermalCrystals.ThermalGreenLocalInput
import ThermalCrystals.EuclideanWeyl

/-! # One canonical measurable law for the physical interior Ewald pair energy -/
noncomputable section
open MeasureTheory Set Finset
namespace ThermalCrystals.BlobBudget
open CanonicalOccupations

def SignedSlaterMarginals {n d : ℕ} (S : Lattice) (G : Cell → ℝ) (floorCost : ℝ)
    (rows : Fin d → Cell → ℝ) (prob : Finset (Fin d) → ℝ) (ρ : Cell → ℝ) : Prop :=
  let μ := cellMeasure S
  SlaterMarginals (N:=n) S rows prob ρ ∧
    (∫ z : Cell × Cell, G (z.1-z.2)*moment prob (fun I => occupiedPair μ rows n I z.1 z.2)
      ∂μ.prod μ)/2 ≤ (∫ z : Cell × Cell, G (z.1-z.2)*(ρ z.1*ρ z.2) ∂μ.prod μ)/2 + floorCost*(n+2:ℝ)/2

end ThermalCrystals.BlobBudget
