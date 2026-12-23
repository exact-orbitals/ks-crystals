module

public import ThermalCrystals.Ground.TwoTagSecondTrace
public import ThermalCrystals.Ground.NormingLowerPairing
public import ThermalCrystals.Ground.TwoHoleMultiplierIMS
public import ThermalCrystals.Ground.SphereAntipode
public import ThermalCrystals.Ground.ConormalLinearModes
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import ThermalCrystals.Ground.MixedJetOrders
public import ThermalCrystals.Ground.MixedReflection
public import ThermalCrystals.Ground.TwoTagSymbolBounds
public import ThermalCrystals.Ground.TwoHoleMask

/-!
# Clamping a real number to a symmetric interval
-/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
/-- The clamp of a real number to `[-w, w]`. -/
def clampAbs (w s : ℝ) : ℝ := max (-w) (min w s)

theorem clampAbs_of_abs_le {w s : ℝ} (h : |s| ≤ w) : clampAbs w s = s := by
  unfold clampAbs
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]

theorem abs_clampAbs_le {w : ℝ} (hw : 0 ≤ w) (s : ℝ) : |clampAbs w s| ≤ w := by
  unfold clampAbs
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

end ThermalCrystals.Ground
