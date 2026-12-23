module

public import ThermalCrystals.Ground.RetainedChartLimits
public import ThermalCrystals.Ground.TagMultipliers
public import ThermalCrystals.Ground.TestedChartExists
public import ThermalCrystals.Ground.TwoTagLifted

/-! # The two-tag chart of a sequence with retained contact

If the contact at a second nucleus does not tend to zero, there is a subsequence with a two-tag
chart. -/

@[expose] public noncomputable section

namespace ThermalCrystals.Ground.RetainedSequence

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (U : RetainedSequence M c)

/-- **A sequence with retained contact has a two-tag chart.** -/
theorem exists_retainedChart
    : Nonempty U.RetainedChart :=
  (U.exists_testedChart).elim
    fun P => P.exists_retainedChart

end ThermalCrystals.Ground.RetainedSequence
