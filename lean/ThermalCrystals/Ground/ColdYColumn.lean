import ThermalCrystals.Ground.LiftColumnFactor
import ThermalCrystals.Ground.LiftGraphRead
import ThermalCrystals.Ground.ColdYStep

/-! # Evaluation of a column of energy graphs

The graph value can be read by taking the form column first and
then applying its evaluation in each fiber. This identity is independent
of how the graph was built and of the cutoffs used on either axis.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Evaluation of each graph in a column factors through its form row. -/
theorem energyValue_column (I : F →L[ℝ] H) (u : Column 3 (energyGraph n I)) :
    (energyValue (n := n) I).compLpL 2 volume u =
      (I.compLpL 2 (volume : Measure (Space n))).compLpL 2 volume
        ((energyTransverse (n := n) I).compLpL 2 volume u) :=
  ColumnTransport.factor (n := 3) (energyTransverse (n := n) I)
    (I.compLpL 2 (volume : Measure (Space n))) (energyValue (n := n) I)
    (energyValue_apply (n := n) I) u

/-- Read the transverse columns in Y and then in X. -/
def formColumn (I : F →L[ℝ] H) :
    energyGraph 3 (energyValue (n := n) I) →L[ℝ] Column 3 (Column n F) :=
  ((energyTransverse (n := n) I).compLpL 2 (volume : Measure Phys)).comp
    (energyTransverse (n := 3) (energyValue (n := n) I))

abbrev YSeed (I : F →L[ℝ] H) (u : Column 3 (Column n H)) :=
  FirstRows (energyValue (n := n) I) (formColumn (n := n) I) u

/-- Explicit action of the two form projections. -/
theorem formColumn_apply (I : F →L[ℝ] H) (w : energyGraph 3 (energyValue (n := n) I)) :
    formColumn (n := n) I w =
      (energyTransverse (n := n) I).compLpL 2 (volume : Measure Phys)
        (energyTransverse (n := 3) (energyValue (n := n) I) w) := rfl

/-- The ambient value is the evaluation of this very form column. -/
theorem formColumn_value (I : F →L[ℝ] H) (w : energyGraph 3 (energyValue (n := n) I)) :
    energyValue (n := 3) (energyValue (n := n) I) w =
      (I.compLpL 2 (volume : Measure (Space n))).compLpL 2 volume (formColumn (n := n) I w) := by
  let V := energyValue (n := n) I
  let L := I.compLpL 2 (volume : Measure (Space n))
  exact (energyValue_apply (n := 3) V w).trans
    ((energyValue_column (n := n) I (energyTransverse (n := 3) V w)).trans
      (congrArg (L.compLpL 2 (volume : Measure Phys)) (formColumn_apply (n := n) I w).symm))

end ThermalCrystals.Ground.ColdGain
