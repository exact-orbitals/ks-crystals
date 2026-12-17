import ThermalCrystals.GibbsPreparedWedge
/-! # Mass of the global fixed-spin preparation over all local occupation chambers -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace
namespace ThermalCrystals.PhysicalBoundary
variable {N : ℕ}

abbrev innerCount (I : Finset (Fin N)) := Fintype.card {k : Fin N // k ∈ I}
abbrev outerCount (I : Finset (Fin N)) := Fintype.card {k : Fin N // k ∉ I}

/-- Use each subset of physical labels once, including the vacuum and full interior. -/
def maskChart (I : Finset (Fin N)) : Fin (innerCount I) ⊕ Fin (outerCount I) ≃ Fin N :=
  ((Fintype.equivFin {k : Fin N // k ∈ I}).symm.sumCongr
    (Fintype.equivFin {k : Fin N // k ∉ I}).symm).trans (Equiv.sumCompl (fun k => k ∈ I))

/-- One-body data defining the conditional trial inside a local occupation block. -/
structure ChamberRows (S : Lattice) (U : Set Cell) (n : ℕ) where
  row : SectorConfig n → Fin n → C(Cell,ℝ)
  measurable : ∀ i, Measurable (fun q : SectorConfig n × Cell => row q.1 i q.2)
  orthonormal : ∀ y i j, (∫ x, row y i x * row y j x ∂cellMeasure S) = if i=j then 1 else 0
  supported : ∀ y i x, x ∉ U → row y i x = 0

end ThermalCrystals.PhysicalBoundary
