module

public import ThermalCrystals.GibbsInsideReplacement

/-! Labels inside and outside: a set `I` of labels and its complement, each numbered from zero. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace
namespace ThermalCrystals.Interacting
variable {N : ℕ}

/-- The number of labels in `I`. -/
abbrev innerCount (I : Finset (Fin N)) := Fintype.card {k : Fin N // k ∈ I}
/-- The number of labels not in `I`. -/
abbrev outerCount (I : Finset (Fin N)) := Fintype.card {k : Fin N // k ∉ I}

/-- A numbering of the labels in `I` followed by those not in `I`. -/
def maskChart (I : Finset (Fin N)) : Fin (innerCount I) ⊕ Fin (outerCount I) ≃ Fin N :=
  ((Fintype.equivFin {k : Fin N // k ∈ I}).symm.sumCongr
    (Fintype.equivFin {k : Fin N // k ∉ I}).symm).trans (Equiv.sumCompl (fun k => k ∈ I))

end ThermalCrystals.Interacting
