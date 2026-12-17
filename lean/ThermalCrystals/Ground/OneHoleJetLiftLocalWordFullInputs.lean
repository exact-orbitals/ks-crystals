import ThermalCrystals.Ground.OneHoleJetLiftLocalWordFullRadial

/-! # Physical unprojected inputs at the fourth coordinate

The previous physical estimates give orders 3, 4, 5 and 6 in order
of polynomial degree. At degree four multiplication of the cubic
row by a smooth coordinate on a plateau preserves order six.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal
open private LiftRegularity.cutoff_smaller_radius from
  ThermalCrystals.Ground.PhysicalGroundFirstGainSourceGauge

theorem OneHoleChartOrder.at_zero {Λ : Lattice} {M : NeutralMotif Λ}
    {f : OneHoleChartFamily M} {s : ℕ} {φ : Cutoff 3} (h : OneHoleChartOrder f s φ) :
    OneHoleWordAt f 0 s φ := by
  obtain ⟨B,L,hB,a⟩ := h
  refine ⟨B,L,hB,?_⟩
  intro l hl hL E
  obtain ⟨u,b,r⟩ := a l hl hL E
  exact ⟨u,r,by simpa [angularTail] using b⟩

end ThermalCrystals.Ground
