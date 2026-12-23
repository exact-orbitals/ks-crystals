module

public import ThermalCrystals.Ground.LiftWeightedIMS
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Topology.MetricSpace.Thickening

/-! # Differentiating a weak energy equation inside the original open chart -/

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H V : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Physical values supported on a compact subset of the original chart. -/
def InteriorEnergyTest (I : F →L[ℝ] H) (U : Set (Euclid n)) (θ : energyGraph n I) : Prop :=
  ∃ C : Set (Euclid n), IsCompact C ∧ C ⊆ U ∧ ∀ᵐ x ∂volume, x ∉ C → energyValue I θ x=0

end ThermalCrystals.Ground.LiftRegularity
