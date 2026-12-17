import ThermalCrystals.Ground.OneHoleJetLiftLocalFiveSource

/-! # The collar of the quadratic physical column

With θ = xⱼ χ the first derivative of xᵢ θ has two terms. Each
has an ordinary coordinate H⁴ estimate, even when i = j. No estimate
of the fourth derivative of the unweighted physical column is used.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

private theorem axis_support (χ : Cutoff 3) (i : Fin 3) :
    tsupport (⇑(oneHoleCoordCut χ i)) ⊆ tsupport (⇑χ) := by
  change tsupport ((⇑χ) * (fun x : Phys => x i)) ⊆ tsupport (⇑χ)
  exact tsupport_mul_subset_left

end ThermalCrystals.Ground
