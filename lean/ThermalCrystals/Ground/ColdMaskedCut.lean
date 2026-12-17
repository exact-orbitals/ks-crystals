import ThermalCrystals.Ground.LiftTransverseMask

/-! # The value of a cut, masked state -/

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity

variable {Q H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A cutoff on a masked state gives the same value as cutting the
observed column. No assumption on the support of a test is needed. -/
theorem maskedCutValue (V : Q →L[ℝ] H) (M : Q →L[ℝ] Q) (N K : H →L[ℝ] H)
    (cmp : V.comp M = N.comp V) (w : energyGraph 3 V) (η : Cutoff 3) :
    cutColumn η (K.compLpL 2 (volume : Measure Phys)
      (N.compLpL 2 (volume : Measure Phys) (energyValue V w))) =
      K.compLpL 2 (volume : Measure Phys) (energyValue V (cutEnergy V η (transverseMask V M N cmp w))) := by
  let v := transverseMask V M N cmp w
  have value := (cutEnergy_value V η v).trans
    (congrArg (cutColumn η) (transverseMask_value V M N cmp w))
  have move := cutColumn_compLp K η (N.compLpL 2 volume (energyValue V w))
  exact ((congrArg (K.compLpL 2 (volume : Measure Phys)) value).trans move).symm

end ThermalCrystals.Ground.ColdGain
