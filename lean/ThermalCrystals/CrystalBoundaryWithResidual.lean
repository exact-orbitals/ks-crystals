import ThermalCrystals.PrimitiveMotifNuclearBounds

/-! # Common Bloch inverse and cubic residual for the same Gibbs density -/
noncomputable section
open MeasureTheory
namespace ThermalCrystals.PhysicalBoundary

/-- A density of the selected Gibbs limit, its physical distributional
Laplacian, and a single common Bloch potential with the cubic residual. -/
def CrystalBoundaryWithResidual : Prop :=
  ∀ (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ), 0 < β →
    ∀ (ν : Measure Cell) [IsFiniteMeasure ν], IsGibbsLimit M β ν →
      ∃ (d : C(Cell, ℝ)) (g v : Cell → ℝ),
        (∃ m > (0:ℝ), ∀ θ, m ≤ d θ) ∧
        ν = (cellMeasure Λ).withDensity (fun θ => ENNReal.ofReal (d θ)) ∧
        (∫ θ, d θ ∂cellMeasure Λ) = M.q ∧ IsLaplacian Λ d g ∧ MemLp g 2 μcell ∧
        WeakCellL3 Λ v ∧ Nonempty (BlochFDRep Λ β 0 v d) ∧
        MemLp (fun θ => v θ - g θ/(4*d θ)) 3 μcell ∧
        ∀ w μ, MemLp w 3 μcell → ¬ Nonempty (BlochFDRep Λ β μ w d)

end ThermalCrystals.PhysicalBoundary
