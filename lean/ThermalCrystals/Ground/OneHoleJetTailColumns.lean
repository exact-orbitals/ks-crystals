module

public import ThermalCrystals.Ground.ConormalGraphFamily
public import ThermalCrystals.Ground.ConormalWordSources
public import ThermalCrystals.Ground.OneHoleJetRowColumn

/-! # Chart columns of a conormal graph family

A conormal graph family through order `N` is a family of chart columns in the sense of
`ConormalChartColumns`: the column is the first graph coordinate, the gradient the second.
-/

@[expose] public noncomputable section
open MeasureTheory
namespace ThermalCrystals.Ground.ColumnRegularity

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace ConormalGraphFamily

variable {E : F →L[ℂ] H} {N : ℕ}

/-- The chart columns of a conormal graph family. -/
def toColumns (C : ConormalGraphFamily E N) : ConormalChartColumns E N where
  column w := (C.level w).val.fst
  dx w j := (C.level w).val.snd j
  weak w _ := by
    have h := (TransverseDomain.mem_graph_iff _ _).mp (C.level w).property
    exact weakGrad_congr h (E.coeFn_compLp' _)
      (fun _ => Filter.EventuallyEq.rfl)
  successor v w hw := (E.coeFn_compLp' (C.level (v :: w)).val.fst).symm.trans (C.next v w hw)

end ConormalGraphFamily

end ThermalCrystals.Ground.ColumnRegularity
