import ThermalCrystals.Ground.LiftChartCommutator

/-! # One derivative on the smaller chart from an equation on padded tests -/

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace ContDiff BoundedContinuousFunction
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H V : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Moving a chart cutoff from this one prescribed test to the solution puts the
kinetic commutator in L². Only the equation for this cutoff test is used. -/
theorem localized_energy_equation_at (I : F →L[ℝ] H) (P : F →L[ℝ] V) (χ : Cutoff n)
    (w : energyGraph n I) (G : Column n H) (S : Column n V)
    (θ : energyGraph n I) (equation :
      inner ℝ w (cutEnergy I χ θ) = inner ℝ G (energyValue I (cutEnergy I χ θ)) +
        inner ℝ S (P.compLpL 2 volume (energyTransverse I (cutEnergy I χ θ)))) :
    inner ℝ (cutEnergy I χ w) θ =
      inner ℝ (cutColumn χ G - chartError I χ w) (energyValue I θ) +
        inner ℝ (cutColumn χ S) (P.compLpL 2 volume (energyTransverse I θ)) := by
  rw [chart_energy_commutator I χ w θ,equation,cutEnergy_value,cutEnergy_transverse,
    cutColumn_compLp,← cutColumn_symmetric χ G,← cutColumn_symmetric χ S,inner_sub_left]
  ring

end ThermalCrystals.Ground.LiftRegularity
