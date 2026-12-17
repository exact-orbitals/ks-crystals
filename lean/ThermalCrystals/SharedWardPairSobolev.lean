import ThermalCrystals.Defs
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-! # Mixed pair-column bound on a physical chart

Use ordinary Hilbert-valued Sobolev on the first tag of a second-tag gradient
column. Interpolation between two and six gives the cubic norm, with a
constant independent of the dimension of the spectator space. -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal

namespace ThermalCrystals.SharedWard

private theorem two_six_three_halves : ENNReal.HolderTriple 2 6 (3/2) := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp)).mp
  norm_num [ENNReal.toReal_add, ENNReal.toReal_inv, ENNReal.toReal_div]

/-- The norm on the left is the squared L³ norm of a Hilbert-valued column.
Applying this to the second-tag gradient requires one mixed derivative on the
right. The elementary inequality `2|p|²|q|² ≤ |p|⁴+|q|⁴` bounds it by the
two directional H² traces. -/
theorem chart_column_cubic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : Phys → E} (hu : ContDiff ℝ 1 u) (compact : HasCompactSupport u) :
    eLpNorm (fun x => ‖u x‖ ^ 2) (3/2) volume ≤
      eLpNorm u 2 volume *
        (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Phys) 2 *
          eLpNorm (fderiv ℝ u) 2 volume) := by
  have : ENNReal.HolderTriple 2 6 (3/2) := two_six_three_halves
  have hmeas := hu.continuous.aestronglyMeasurable.norm (μ := (volume : Measure Phys))
  have h := eLpNorm_smul_le_mul_eLpNorm (p:=2) (q:=6) (r:=3/2) hmeas hmeas
  have holder : eLpNorm (fun x => ‖u x‖ ^ 2) (3/2) volume ≤
      eLpNorm u 2 volume * eLpNorm u 6 volume := by
    change eLpNorm (fun x => ‖u x‖ * ‖u x‖) (3/2) volume ≤ _ at h
    simpa only [← sq, eLpNorm_norm u hu.continuous.aestronglyMeasurable] using h
  have sob := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure Phys) hu compact
    (p := (2:ℝ≥0)) (p' := (6:ℝ≥0)) (by norm_num) (by simp) (by norm_num)
  exact holder.trans (mul_le_mul_right (by simpa using sob) _)

end ThermalCrystals.SharedWard
