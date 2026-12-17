import ThermalCrystals.Ground.GenericConormalGraphFamily
import ThermalCrystals.Ground.LiftAdmissibleFirstGain

/-! # The first mixed-energy estimate on the genuinely forced conormal descendant -/

noncomputable section
open MeasureTheory Metric Set
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.ColumnEngine
open LiftRegularity
open private weakGradient_comp from ThermalCrystals.Ground.GenericConormalTagFormEquation
open private gradient_rowsOf from ThermalCrystals.Ground.LiftChartEnergy
attribute [local instance] InnerProductSpace.complexToReal
local notation "μ" => (volume : Measure Phys)

namespace ConormalGraphFamily
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [TopologicalSpace.SeparableSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {E : F →L[ℂ] H} {N : ℕ}
local notation "I" => E.restrictScalars ℝ

/-- The actual graph-family row can be used at the top registered word order.
Its definition already includes all three ambient first derivatives. -/
def mixedWord (A : ConormalGraphFamily E N) (w : List ConormalGenerator) : energyGraph 3 I :=
  energyOf I (A.columns.column w) (A.columns.dx w)
    (weakGradient_congr_ae (A.columns_weak w) ((E.restrictScalars ℝ).coeFn_compLpL (A.columns.column w)).symm (fun _ => .rfl))

omit [TopologicalSpace.SeparableSpace F] in
@[simp] theorem mixedWord_transverse (A : ConormalGraphFamily E N) (w : List ConormalGenerator) :
    energyTransverse I (A.mixedWord w)=A.columns.column w := rfl

omit [TopologicalSpace.SeparableSpace F] in
@[simp] theorem mixedWord_gradient (A : ConormalGraphFamily E N) (w : List ConormalGenerator) (i : Fin 3) :
    energyGradient I i (A.mixedWord w)=A.columns.dx w i := gradient_rowsOf _ _ _

end ConormalGraphFamily
end ThermalCrystals.Ground.ColumnEngine
