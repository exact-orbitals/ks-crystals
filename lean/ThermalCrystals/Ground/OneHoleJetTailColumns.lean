import ThermalCrystals.Ground.GenericConormalGraphFamily
import ThermalCrystals.Ground.GenericConormalWordSources
import ThermalCrystals.Ground.OneHoleJetRowColumn

/-! # Chart columns of a conormal graph family

A conormal graph family through order `N` is a family of chart columns in the sense of
`ConormalChartColumns`: the column is the first graph coordinate, the gradient the second.

* `ConormalGraphFamily.toColumns`: the conversion.
* `ConormalGraphFamily.toColumns_column`: the column of a word is the first graph coordinate.
-/

noncomputable section
open MeasureTheory
namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)
local notation "X(" E ")" => TransverseDomain.graph (ContinuousLinearMap.compLpL 2 μ E)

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
    exact ColumnChart.congr_ae h (E.coeFn_compLp' _)
      (fun _ => Filter.EventuallyEq.rfl)
  successor v w hw := (E.coeFn_compLp' (C.level (v :: w)).val.fst).symm.trans (C.next v w hw)

omit [CompleteSpace F] in
@[simp] theorem toColumns_column (C : ConormalGraphFamily E N) (w : List ConormalGenerator) :
    C.toColumns.column w = (C.level w).val.fst := rfl

end ConormalGraphFamily

end ThermalCrystals.Ground.ColumnEngine
